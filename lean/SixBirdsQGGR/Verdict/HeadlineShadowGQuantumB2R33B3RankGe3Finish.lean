import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R33B3RankGe3Close

/-!
# Super-Nova Laws, Cross-Site Split Invariance, 3-Probe Universal Monomiality, Localized Non-Partner Monomiality & Decoupled Gauge Closure
(`V2.V.ROWS.Q.3.3B3`, Cell 1 `3B3_C1_RANK_GE3_V2`, strictly additive on `#239` `RankGe3Close`)

Imports ONLY verified module `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R33B3RankGe3Close`
with ZERO edits to any frozen file or frozen overlay and strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## Structural Laws & Upgraded Cell-1 Return Proved Here (Arbitrary Finite Nonempty `B`, ZERO `hSliceA`/`hSliceB`)
1. **Law SN-1 (`b2r3_3b3_superNova_modulus_eq`, `b2r3_3b3_superNova_asym_false`):**
   Every `V ∈ InSignedPacketSpan ctx` has `Complex.normSq (CO(V) a b) = Complex.normSq (CO(V) b a)`
   for all `a ≠ b` (ZERO `|c₀|`, ZERO `det`, ZERO `K_A`/`K_B`). Any strictly one-way observable
   (`CO(V) a b ≠ 0 ∧ CO(V) b a = 0`) yields `False` immediately.
2. **Law SN-2 (`b2r3_3b3_splitA_no_single_overlap`, `b2r3_3b3_splitB_no_single_overlap`):**
   For any same-site gates `g₁, g₂ ∈ ctx.G`, no split output pair `{m0, m1}` of `g₁` can overlap
   the split set `S₂` of `g₂` in exactly one wire (`m0 ∉ S₂ → m1 ∉ S₂`), proved using ONLY Law SN-1,
   `hEqA`/`hEqB`, `Tr(ω) = 1`, and `2 × 2` unitary orthogonality (ZERO `|c₀|`, ZERO `det`, ZERO `K_A`/`K_B`).
3. **Law O-5 (`b2r3_3b3_crossSite_splitSet_invariance`, `b2r3_3b3_crossSite_splitSet_invariance_B`):**
   Using `g * ((Z_A ⊗ E01_B) ⊗ 1) * gᴴ` conjugated by `h` together with `det(diagBlockB0 ω) ≠ 0`
   (resp. `det(diagBlockA0 ω) ≠ 0`) and Law SN-1 (ZERO `|c₀|`), every opposite-site split pair `(uB, jB)`
   cannot straddle `S_A_out(g)` vs local outputs of `g`, nor equal opposite outputs `(m0, m1)`.
4. **Law M-3 Core Algebra (`b2r3_3b3_unitary_monomial_of_three_probes`):**
   Universal 3-probe `2 × 2` unitary monomiality algebra (`V0ᴴ * V1` diag + `V0 * V1ᴴ` diag +
   `star (V0 0 0) * V0 0 1 + star (V1 0 0) * V1 0 1 = 0` ⇒ `IsZNorm2 V0 ∧ IsZNorm2 V1`) with ZERO
   cancellation loophole across all `(V0, V1) ∈ U(2) × U(2)`.
5. **Localized Non-Partner Monomiality (`b2r3_3b3_nonPartner_monomial`, `b2r3_3b3_nonPartner_monomial_B`):**
   Using `splitA_pullback_proj_sub` (`Z_A ⊗ (Q_{n0} + Q_{n1})`) + `r3_3B3_no_terminal_of_maxComp_le_two`,
   any pure-local gate `lA` mapping split output `m0` of `g₁` to split input `n0` of `g₂` without
   preserving its split partner (`σ m1 ≠ n1`) is unconditionally forced to satisfy `IsZNorm2 (U m0)`
   (ZERO dependence on other split pairs, ZERO `det`, ZERO `K_A`/`K_B`).
6. **Decoupled `OffA + OffB` `DiagZero` Theorem & Upgraded Cell-1 Return
   (`b2r3_3b3_decoupled_gauge_false`, `b2r3_3b3_cell1_decoupled_red`, `b2r3_3b3_2cell_decoupled_red`):**
   Strictly upgrades `#239`'s coupled `IsConsistentMonomialGauge w` (which was falsified by `C-H`)
   to the decoupled `(RA, RB, UA, VB)` invariant `IsDecoupledMonomialGauge w`, discharging ALL `C-H`
   words, ALL pure-`siteA` + `siteB`-local words, ALL pure-`siteB` + `siteA`-local words, and all
   decoupled-gauge words directly to `False`, and wiring honestly into frozen `b2r3_3b3_rank_2cell_partition`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Close HeadlineShadowGQuantumB2R3Uncond HeadlineShadowGQuantumB2R3Finish3B3 HeadlineShadowGQuantumB2R3PrefixMatter3B3
open HeadlineShadowGQuantumB2R3PrefixSplit3B3 HeadlineShadowGQuantumB2R3SplitProj3B3
open HeadlineShadowGQuantumB2R3PairAppend3B3 HeadlineShadowGQuantumB2R3FirstExitOrbit3B3 HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3FinitePartition
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell1Laws
open HeadlineShadowGQuantumB2R3SaturatedOrbit3B3Cell2Close

section B2R33B3RankGe3Finish

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B]

private lemma qubit_cases (x : Qubit) : x = 0 ∨ x = 1 := by
  fin_cases x <;> decide

private lemma qubit_ne_one_sub (c : Qubit) : c ≠ 1 - c := by
  fin_cases c <;> decide

private lemma qubit_eq_or_one_sub (c x : Qubit) : x = c ∨ x = 1 - c := by
  fin_cases c <;> fin_cases x <;> decide

private lemma phase_opp_swap {φ0 φ1 ψ0 ψ1 : ℂ}
    (hφ1 : φ1 * star φ1 = 1) (hψ0 : ψ0 * star ψ0 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0)) :
    ψ0 * star ψ1 = -(φ0 * star φ1) := by
  have h1 : (ψ0 * star ψ1) * (φ1 * star φ1) = -(ψ0 * star ψ0) * (φ0 * star φ1) := by
    calc (ψ0 * star ψ1) * (φ1 * star φ1)
        = ψ0 * (star ψ1 * φ1) * star φ1 := by ring
      _ = ψ0 * (-(star ψ0 * φ0)) * star φ1 := by rw [hOpp]
      _ = -(ψ0 * star ψ0) * (φ0 * star φ1) := by ring
  rw [hφ1, hψ0, mul_one, neg_one_mul] at h1
  exact h1

private lemma unit_mul_ne_zero {z : ℂ} (hz : z * star z = 1) : z ≠ 0 := by
  intro h; rw [h, zero_mul] at hz; exact zero_ne_one hz

private lemma localLiftB_unitary_left (h : SiteGate B) (hL : (localLiftB h)ᴴ * localLiftB h = 1) :
    hᴴ * h = 1 := by
  ext ⟨b1, m1⟩ ⟨b2, m2⟩
  have he := congrFun (congrFun hL ((0, b1), m1)) ((0, b2), m2)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at he ⊢
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] at he
  simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, ↓reduceIte, one_ne_zero,
    star_zero, zero_mul, Finset.sum_const_zero, add_zero] at he
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)]
  simpa using he

private lemma diagBlockA0_trace_eq_half (ω : PMat) (hTr : ω.trace = 1)
    (hEqA : ∀ b d : Qubit, ω (0, b) (0, d) = ω (1, b) (1, d)) :
    (diagBlockA0 ω).trace = (1 / 2 : ℂ) := by
  have hTot : ω.trace = 2 * (diagBlockA0 ω).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, diagBlockA0,
      Fintype.sum_prod_type, Fin.sum_univ_two, hEqA]
    ring
  rw [hTr] at hTot
  linear_combination -hTot / 2

private lemma diagBlockB0_trace_eq_half (ω : PMat) (hTr : ω.trace = 1)
    (hEqB : ∀ a c : Qubit, ω (a, 0) (c, 0) = ω (a, 1) (c, 1)) :
    (diagBlockB0 ω).trace = (1 / 2 : ℂ) := by
  have hTot : ω.trace = 2 * (diagBlockB0 ω).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, diagBlockB0,
      Fintype.sum_prod_type, Fin.sum_univ_two, hEqB]
    ring
  rw [hTr] at hTot
  linear_combination -hTot / 2

private lemma diagBlockB0_posSemidef (ω : PMat) (hPos : ω.PosSemidef) :
    (diagBlockB0 ω).PosSemidef := by
  let P : CMatrix Path Qubit := Matrix.of fun p a => if p = (a, 0) then 1 else 0
  have hEq : diagBlockB0 ω = Pᴴ * ω * P := by
    ext a1 a2
    simp only [diagBlockB0, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P]
    rw [Finset.sum_eq_single (a2, 0)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (a1, 0)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · intro q _ hq; simp [hq]
    · simp
  rw [hEq]
  exact hPos.conjTranspose_mul_mul_same P

private lemma posSemidef_det_ne_zero_quad_pos (R : QMat) (hPos : R.PosSemidef) (hDet : R.det ≠ 0)
    (v : Qubit → ℂ) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ R.mulVec v).re := by
  have h0 := hPos.dotProduct_mulVec_nonneg v
  have hNonneg : 0 ≤ (star v ⬝ᵥ R.mulVec v).re := (Complex.nonneg_iff.mp h0).1
  refine lt_of_le_of_ne hNonneg ?_
  intro hEq0
  have hQuad0 : star v ⬝ᵥ R.mulVec v = 0 :=
    Complex.ext hEq0.symm (Complex.nonneg_iff.mp h0).2.symm
  have hMul0 : R.mulVec v = 0 := (hPos.dotProduct_mulVec_zero_iff v).mp hQuad0
  have hInj : Function.Injective R.mulVec := by
    have hUnit : IsUnit R.det := isUnit_iff_ne_zero.mpr hDet
    intro x y hxy
    have h1 := congrArg (R⁻¹).mulVec hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hUnit,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  exact hv (hInj (hMul0.trans (Matrix.mulVec_zero R).symm))

private def matE01 : QMat := Matrix.of ![![(0 : ℂ), 1], ![0, 0]]
private def matZ2 : QMat := Matrix.of ![![(1 : ℂ), 0], ![0, -1]]

private lemma abs_trace_R0_conj_Z_lt_half (R : QMat) (hPos : R.PosSemidef) (hDet : R.det ≠ 0)
    (hTr : R.trace = (1 / 2 : ℂ)) (U : QMat) (hUr : U * Uᴴ = 1) :
    |(R * (U * matZ2 * Uᴴ)).trace.re| < (1 / 2 : ℝ) := by
  let Z : QMat := matZ2
  let u0 : Qubit → ℂ := fun a => U a 0
  let u1 : Qubit → ℂ := fun a => U a 1
  have hUl : Uᴴ * U = 1 := mul_eq_one_comm.mp hUr
  have hu0_ne : u0 ≠ 0 := by
    intro hz
    have h1 := congrFun (congrFun hUl 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have h0 : ∀ a, U a 0 = 0 := fun a => congrFun hz a
    simp [h0] at h1
  have hu1_ne : u1 ≠ 0 := by
    intro hz
    have h1 := congrFun (congrFun hUl 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have h0 : ∀ a, U a 1 = 0 := fun a => congrFun hz a
    simp [h0] at h1
  have hq0_pos : 0 < (star u0 ⬝ᵥ R.mulVec u0).re := posSemidef_det_ne_zero_quad_pos R hPos hDet u0 hu0_ne
  have hq1_pos : 0 < (star u1 ⬝ᵥ R.mulVec u1).re := posSemidef_det_ne_zero_quad_pos R hPos hDet u1 hu1_ne
  have hSum : (star u0 ⬝ᵥ R.mulVec u0) + (star u1 ⬝ᵥ R.mulVec u1) = (1 / 2 : ℂ) := by
    have hEq : (star u0 ⬝ᵥ R.mulVec u0) + (star u1 ⬝ᵥ R.mulVec u1) = (Uᴴ * R * U).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, u0, u1, Fin.sum_univ_two]
      ring
    rw [hEq, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUr, Matrix.mul_one, hTr]
  have hDiff : (R * (U * Z * Uᴴ)).trace =
      (star u0 ⬝ᵥ R.mulVec u0) - (star u1 ⬝ᵥ R.mulVec u1) := by
    calc (R * (U * Z * Uᴴ)).trace
        = (Uᴴ * R * U * Z).trace := by
          rw [Matrix.mul_assoc U Z Uᴴ, ← Matrix.mul_assoc R U (Z * Uᴴ),
            ← Matrix.mul_assoc (R * U) Z Uᴴ, Matrix.trace_mul_comm,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (star u0 ⬝ᵥ R.mulVec u0) - (star u1 ⬝ᵥ R.mulVec u1) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Z, matZ2, dotProduct, Matrix.mulVec, Pi.star_apply, u0, u1, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
  have hSumRe : (star u0 ⬝ᵥ R.mulVec u0).re + (star u1 ⬝ᵥ R.mulVec u1).re = (1 / 2 : ℝ) := by
    have h := congrArg Complex.re hSum
    simpa using h
  have hDiffRe : (R * (U * Z * Uᴴ)).trace.re =
      (star u0 ⬝ᵥ R.mulVec u0).re - (star u1 ⬝ᵥ R.mulVec u1).re := by
    rw [hDiff]; simp
  rw [hDiffRe, abs_lt]
  constructor <;> linarith

/-! ### Section 1: Super-Nova Laws (`SN-1`, `SN-2`, and Cross-Site `O-5`) -/

/-- **Law SN-1 (Super-Nova Modulus Symmetry):**
Every observable `V ∈ InSignedPacketSpan ctx` has `‖CO(V) a b‖² = ‖CO(V) b a‖²` for all `a ≠ b`
(ZERO `|c₀|`, ZERO `det`, ZERO `K_A`/`K_B`). -/
theorem b2r3_3b3_superNova_modulus_eq [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (V : Gate B) (hV : InSignedPacketSpan ctx V) (a b : Bus B) (hab : a ≠ b) :
    Complex.normSq (compressedObservable ctx.ω.matrix V a b) =
      Complex.normSq (compressedObservable ctx.ω.matrix V b a) := by
  obtain ⟨D, α, hEq⟩ := inSignedPacketSpan_inStrictB2L ctx H hDiag hNe hKern V hV
  have h1 : compressedObservable ctx.ω.matrix V a b = α * H a b := by
    have h := congrFun (congrFun hEq a) b
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, hab] using h
  have h2 : compressedObservable ctx.ω.matrix V b a = α * H b a := by
    have h := congrFun (congrFun hEq b) a
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, hab.symm] using h
  have hHba : H b a = star (H a b) := by
    have h := congrFun (congrFun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [h1, h2, hHba, map_mul, map_mul, Complex.star_def, Complex.normSq_conj]

/-- **Law SN-1 Corollary (Super-Nova Strictly One-Way Kill):**
Any `V ∈ InSignedPacketSpan ctx` with `CO(V) a b ≠ 0` and `CO(V) b a = 0` (`a ≠ b`) immediately
contradicts strict B2 (`False`, ZERO `|c₀|`, ZERO `det`, ZERO `K_A`/`K_B`)! -/
theorem b2r3_3b3_superNova_asym_false [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (V : Gate B) (hV : InSignedPacketSpan ctx V) (a b : Bus B) (hab : a ≠ b)
    (hNz : compressedObservable ctx.ω.matrix V a b ≠ 0)
    (hZero : compressedObservable ctx.ω.matrix V b a = 0) :
    False := by
  have hEq := b2r3_3b3_superNova_modulus_eq ctx H hH hDiag hNe hKern V hV a b hab
  rw [hZero, map_zero] at hEq
  exact hNz (Complex.normSq_eq_zero.mp hEq)

/-- Exact entry evaluation of `A_g(M_B) = (localLiftA g) * ((E01 ⊗ M_B) ⊗ 1) * (localLiftA g)ᴴ`. -/
private lemma liftA_conj_E01_apply (g : SiteGate B) (MB : QMat)
    (a1 b1 a2 b2 : Qubit) (x y : Bus B) :
    (localLiftA g * ((matE01 ⊗ₖ MB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ)
      ((a1, b1), x) ((a2, b2), y) =
    MB b1 b2 * ∑ z : Bus B, g (a1, x) (0, z) * star (g (a2, y) (1, z)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  have hInner (c2 d2 : Qubit) (z2 : Bus B) :
      (∑ p : Whole (Bus B),
        localLiftA g ((a1, b1), x) p *
          ((matE01 ⊗ₖ MB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) p ((c2, d2), z2)) =
      if c2 = 1 then g (a1, x) (0, z2) * MB b1 d2 else 0 := by
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single z2]
        · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply_eq, ↓reduceIte, mul_one, matE01]
          rcases qubit_cases c2 with rfl | rfl <;> simp
        · intro z1 _ hz1; simp [Matrix.kroneckerMap_apply, hz1]
        · simp
      · intro d1 _ hd1
        refine Finset.sum_eq_zero fun z1 _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hd1]
      · simp
    · intro c1 _ hc1
      refine Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun z1 _ => by
        rcases qubit_cases c1 with rfl | rfl
        · exact (hc1 rfl).elim
        · rcases qubit_cases c2 with rfl | rfl <;> simp [matE01, Matrix.kroneckerMap_apply]
    · simp
  simp_rw [hInner]
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single b2]
    · simp only [↓reduceIte, HeadlineShadowGQFTExclusion.localLiftA_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    · intro d2 _ hd2
      refine Finset.sum_eq_zero fun z2 _ => by
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hd2]
    · simp
  · intro c2 _ hc2
    refine Finset.sum_eq_zero fun d2 _ => Finset.sum_eq_zero fun z2 _ => by simp [hc2]
  · simp

/-- Exact entry evaluation of `O_g = (localLiftA g) * ((Z_A ⊗ E01_B) ⊗ 1) * (localLiftA g)ᴴ`. -/
private lemma liftA_conj_ZA_E01_apply (g : SiteGate B) (a1 b1 a2 b2 : Qubit) (x y : Bus B) :
    (localLiftA g * ((matZ2 ⊗ₖ matE01) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ)
      ((a1, b1), x) ((a2, b2), y) =
    if b1 = 0 ∧ b2 = 1 then
      ∑ z : Bus B,
        (g (a1, x) (0, z) * star (g (a2, y) (0, z)) -
         g (a1, x) (1, z) * star (g (a2, y) (1, z)))
    else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  have hInner (c2 d2 : Qubit) (z2 : Bus B) :
      (∑ p : Whole (Bus B),
        localLiftA g ((a1, b1), x) p *
          ((matZ2 ⊗ₖ matE01) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) p ((c2, d2), z2)) =
      if b1 = 0 ∧ d2 = 1 then
        (if c2 = 0 then g (a1, x) (0, z2) else -g (a1, x) (1, z2))
      else 0 := by
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single c2]
    · rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single z2]
        · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply_eq, ↓reduceIte, mul_one, matZ2, matE01]
          rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases d2 with rfl | rfl <;>
            rcases qubit_cases c2 with rfl | rfl <;> simp
        · intro z1 _ hz1; simp [Matrix.kroneckerMap_apply, hz1]
        · simp
      · intro d1 _ hd1
        refine Finset.sum_eq_zero fun z1 _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hd1]
      · simp
    · intro c1 _ hc1
      refine Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun z1 _ => by
        rcases qubit_cases c1 with rfl | rfl <;> rcases qubit_cases c2 with rfl | rfl <;>
          simp_all [matZ2, Matrix.kroneckerMap_apply]
    · simp
  simp_rw [hInner]
  by_cases hbb : b1 = 0 ∧ b2 = 1
  · rcases hbb with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    rw [Fin.sum_univ_two]
    have hTerm (c : Qubit) :
        (∑ d2 : Qubit, ∑ z2 : Bus B,
          (if (0 : Qubit) = 0 ∧ d2 = 1 then
            (if c = 0 then g (a1, x) (0, z2) else -g (a1, x) (1, z2))
          else 0) * star (localLiftA g ((a2, 1), y) ((c, d2), z2))) =
        ∑ z2 : Bus B,
          (if c = 0 then g (a1, x) (0, z2) else -g (a1, x) (1, z2)) * star (g (a2, y) (c, z2)) := by
      rw [Finset.sum_eq_single 1]
      · refine Finset.sum_congr rfl fun z2 _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
      · intro d2 _ hd2; refine Finset.sum_eq_zero fun z2 _ => by simp [hd2]
      · simp
    rw [hTerm 0, hTerm 1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by simp [sub_eq_add_neg]
  · rw [if_neg hbb]
    refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun d2 _ => Finset.sum_eq_zero fun z2 _ => ?_
    by_cases hd2 : d2 = b2
    · subst hd2; simp [hbb]
    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hd2]

/-- On any `siteA` `IsR3SplitOrLocal g S`, `O_g = (localLiftA g) * ((Z_A ⊗ E01_B) ⊗ 1) * (localLiftA g)ᴴ`
is STRICTLY BUS-DIAGONAL (`x ≠ y → block = 0`), equals `± (I_A ⊗ E01_B)` on split outputs, and
equals `(U * Z_A * Uᴴ) ⊗ E01_B` on local outputs! -/
private lemma liftA_conj_ZA_E01_busDiag (g : SiteGate B) (hgr : g * gᴴ = 1) (S : Set (Bus B))
    (hS : IsR3SplitOrLocal g S) :
    (∀ x y : Bus B, x ≠ y → ∀ a1 b1 a2 b2 : Qubit,
      (localLiftA g * ((matZ2 ⊗ₖ matE01) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ)
        ((a1, b1), x) ((a2, b2), y) = 0) ∧
    (∀ (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
      j ≠ u → m0 ≠ m1 →
      φ0 * star φ0 = 1 → φ1 * star φ1 = 1 → ψ0 * star ψ0 = 1 → ψ1 * star ψ1 = 1 →
      (∀ b k, g (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0) →
      (∀ b k, g (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0) →
      (∀ b k, g (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0) →
      (∀ b k, g (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0) →
      (∀ a1 b1 a2 b2 : Qubit,
        (localLiftA g * ((matZ2 ⊗ₖ matE01) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ)
          ((a1, b1), m0) ((a2, b2), m0) =
        if b1 = 0 ∧ b2 = 1 ∧ a1 = a2 then (1 : ℂ) else 0) ∧
      (∀ a1 b1 a2 b2 : Qubit,
        (localLiftA g * ((matZ2 ⊗ₖ matE01) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ)
          ((a1, b1), m1) ((a2, b2), m1) =
        if b1 = 0 ∧ b2 = 1 ∧ a1 = a2 then (-1 : ℂ) else 0)) ∧
    (∀ (x m : Bus B) (U : QMat), x ∉ S →
      (∀ c k a, g (c, k) (a, x) = if k = m then U c a else 0) →
      (∀ a1 b1 a2 b2 : Qubit,
        (localLiftA g * ((matZ2 ⊗ₖ matE01) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ)
          ((a1, b1), m) ((a2, b2), m) =
        if b1 = 0 ∧ b2 = 1 then (U * matZ2 * Uᴴ) a1 a2 else 0)) := by
  have hRowZ_loc : ∀ x : Bus B, x ∉ S → ∀ (m : Bus B) (U : QMat),
      (∀ c k a, g (c, k) (a, x) = if k = m then U c a else 0) →
      ∀ c a y, y ≠ x → g (c, m) (a, y) = 0 := by
    intro x hx m U hCol c a y hyx
    obtain ⟨mu, U', _, hUr', hCol'⟩ := hS.1 x hx
    have hmu : mu = m := by
      by_contra hne
      have h1 := congrFun (congrFun hUr' 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hZero : ∀ a', U' 0 a' = 0 := fun a' => by
        have hEq := (hCol' 0 mu a').symm.trans (hCol 0 mu a')
        simpa [hne] using hEq
      simp [hZero] at h1
    subst mu
    have hRowNorm : ∑ w : Qubit × Bus B, g (c, m) w * star (g (c, m) w) = 1 := by
      have h := congrFun (congrFun hgr (c, m)) (c, m)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hXNorm : ∑ a' : Qubit, g (c, m) (a', x) * star (g (c, m) (a', x)) = 1 := by
      have h := congrFun (congrFun hUr' c) c
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hCol'] using h
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hXNorm] at hRowNorm
    have hRest : ∑ y' ∈ Finset.univ.erase x, ∑ a' : Qubit,
        (g (c, m) (a', y') * star (g (c, m) (a', y'))).re = 0 := by
      have h1 : ∑ y' ∈ Finset.univ.erase x, ∑ a' : Qubit,
          g (c, m) (a', y') * star (g (c, m) (a', y')) = 0 :=
        add_left_cancel (hRowNorm.trans (add_zero 1).symm)
      have h2 := congrArg Complex.re h1
      simpa using h2
    have hnn1 : ∀ y' ∈ Finset.univ.erase x,
        0 ≤ ∑ a' : Qubit, (g (c, m) (a', y') * star (g (c, m) (a', y'))).re := fun y' _ =>
      Finset.sum_nonneg fun a' _ => by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add]; nlinarith
    have hY := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hRest y
      (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩)
    have hnn2 : ∀ a' ∈ (Finset.univ : Finset Qubit),
        0 ≤ (g (c, m) (a', y) * star (g (c, m) (a', y))).re := fun a' _ => by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add]; nlinarith
    have hA := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hY a (Finset.mem_univ a)
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add] at hA
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · -- Off-diagonal bus blocks vanish identically
    intro x y hxy a1 b1 a2 b2
    rw [liftA_conj_ZA_E01_apply]
    split_ifs with hbb
    · refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ S
      · obtain ⟨j, c, m0, m1, φ0, φ1, ψ0, ψ1, _, _, _, _, _, _, _, _, hZ0, hZ1, _, _⟩ := hS.2 z hz
        have h0 : g (a1, x) (0, z) * star (g (a2, y) (0, z)) = 0 := by
          rw [hZ0, hZ0]; split_ifs with h1 h2
          · exact (hxy (h1.2.trans h2.2.symm)).elim
          · simp
          · simp
          · simp
        have h1 : g (a1, x) (1, z) * star (g (a2, y) (1, z)) = 0 := by
          rw [hZ1, hZ1]; split_ifs with h1 h2
          · exact (hxy (h1.2.trans h2.2.symm)).elim
          · simp
          · simp
          · simp
        rw [h0, h1, sub_zero]
      · obtain ⟨mz, U, _, _, hCol⟩ := hS.1 z hz
        rw [hCol a1 x 0, hCol a2 y 0, hCol a1 x 1, hCol a2 y 1]
        by_cases hxm : x = mz
        · subst hxm; simp [hxy.symm]
        · simp [hxm]
    · rfl
  · -- Split outputs m0 (+I_A) and m1 (-I_A)
    intro u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1
    have hOther : ∀ c m a y, (m = m0 ∨ m = m1) → y ≠ u → y ≠ j → g (c, m) (a, y) = 0 := by
      intro c m a y hm' hyu hyj
      -- From unit-norm row (c, m) already saturated at (0 or 1, u or j)
      have hUnitHit : ∃ z₀ : Qubit × Bus B, (z₀.2 = u ∨ z₀.2 = j) ∧
          g (c, m) z₀ * star (g (c, m) z₀) = 1 := by
        rcases hm' with rfl | rfl
        · rcases qubit_eq_or_one_sub cu c with rfl | rfl
          · exact ⟨(0, u), Or.inl rfl, by rw [hU0, if_pos ⟨rfl, rfl⟩]; exact hφ0⟩
          · exact ⟨(0, j), Or.inr rfl, by rw [hJ0, if_pos ⟨rfl, rfl⟩]; exact hψ0⟩
        · rcases qubit_eq_or_one_sub cu c with rfl | rfl
          · exact ⟨(1, u), Or.inl rfl, by rw [hU1, if_pos ⟨rfl, rfl⟩]; exact hφ1⟩
          · exact ⟨(1, j), Or.inr rfl, by rw [hJ1, if_pos ⟨rfl, rfl⟩]; exact hψ1⟩
      obtain ⟨z₀, hz₀, hNorm1⟩ := hUnitHit
      have hRowNorm : ∑ w : Qubit × Bus B, g (c, m) w * star (g (c, m) w) = 1 := by
        have h := congrFun (congrFun hgr (c, m)) (c, m)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hNorm1] at hRowNorm
      have hRest0 : ∑ w ∈ Finset.univ.erase z₀, (g (c, m) w * star (g (c, m) w)).re = 0 := by
        have h1 : ∑ w ∈ Finset.univ.erase z₀, g (c, m) w * star (g (c, m) w) = 0 :=
          add_left_cancel (hRowNorm.trans (add_zero 1).symm)
        simpa using congrArg Complex.re h1
      have hnn : ∀ w ∈ Finset.univ.erase z₀, 0 ≤ (g (c, m) w * star (g (c, m) w)).re := fun w _ => by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add]; nlinarith
      have hne : (a, y) ≠ z₀ := fun he => by
        have h2 : y = z₀.2 := congrArg Prod.snd he
        rcases hz₀ with h | h
        · exact hyu (h2.trans h)
        · exact hyj (h2.trans h)
      have hTerm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hRest0 (a, y)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add] at hTerm
      exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
    constructor
    · intro a1 b1 a2 b2
      rw [liftA_conj_ZA_E01_apply]
      by_cases hbb : b1 = 0 ∧ b2 = 1
      · rcases hbb with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩]
        have hSum : (∑ z : Bus B, (g (a1, m0) (0, z) * star (g (a2, m0) (0, z)) -
            g (a1, m0) (1, z) * star (g (a2, m0) (1, z)))) =
          (g (a1, m0) (0, u) * star (g (a2, m0) (0, u)) -
            g (a1, m0) (1, u) * star (g (a2, m0) (1, u))) +
          (g (a1, m0) (0, j) * star (g (a2, m0) (0, j)) -
            g (a1, m0) (1, j) * star (g (a2, m0) (1, j))) := by
          rw [← Finset.sum_subset (s₁ := ({u, j} : Finset (Bus B))) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hju.symm]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            rw [hOther a1 m0 0 z (Or.inl rfl) hz.1 hz.2,
                hOther a1 m0 1 z (Or.inl rfl) hz.1 hz.2]; simp
        rw [hSum, hU0, hU0, hU1, hU1, hJ0, hJ0, hJ1, hJ1]
        have hne : cu ≠ 1 - cu := qubit_ne_one_sub cu
        rcases qubit_eq_or_one_sub cu a1 with ha1 | ha1 <;>
          rcases qubit_eq_or_one_sub cu a2 with ha2 | ha2
        · rw [ha1, ha2]; simp [hm, hne]; exact hφ0
        · rw [ha1, ha2]; simp [hm, hne, hne.symm]
        · rw [ha1, ha2]; simp [hm, hne, hne.symm]
        · rw [ha1, ha2]; simp [hm, hne.symm]; exact hψ0
      · rw [if_neg hbb, if_neg (fun h => hbb ⟨h.1, h.2.1⟩)]
    · intro a1 b1 a2 b2
      rw [liftA_conj_ZA_E01_apply]
      by_cases hbb : b1 = 0 ∧ b2 = 1
      · rcases hbb with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩]
        have hSum : (∑ z : Bus B, (g (a1, m1) (0, z) * star (g (a2, m1) (0, z)) -
            g (a1, m1) (1, z) * star (g (a2, m1) (1, z)))) =
          (g (a1, m1) (0, u) * star (g (a2, m1) (0, u)) -
            g (a1, m1) (1, u) * star (g (a2, m1) (1, u))) +
          (g (a1, m1) (0, j) * star (g (a2, m1) (0, j)) -
            g (a1, m1) (1, j) * star (g (a2, m1) (1, j))) := by
          rw [← Finset.sum_subset (s₁ := ({u, j} : Finset (Bus B))) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hju.symm]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            rw [hOther a1 m1 0 z (Or.inr rfl) hz.1 hz.2,
                hOther a1 m1 1 z (Or.inr rfl) hz.1 hz.2]; simp
        rw [hSum, hU0, hU0, hU1, hU1, hJ0, hJ0, hJ1, hJ1]
        have hne : cu ≠ 1 - cu := qubit_ne_one_sub cu
        rcases qubit_eq_or_one_sub cu a1 with ha1 | ha1 <;>
          rcases qubit_eq_or_one_sub cu a2 with ha2 | ha2
        · rw [ha1, ha2]; simp [hm.symm, hne]; exact hφ1
        · rw [ha1, ha2]; simp [hm.symm, hne, hne.symm]
        · rw [ha1, ha2]; simp [hm.symm, hne, hne.symm]
        · rw [ha1, ha2]; simp [hm.symm, hne.symm]; exact hψ1
      · rw [if_neg hbb, if_neg (fun h => hbb ⟨h.1, h.2.1⟩)]
  · -- Local output m (U * Z_A * Uᴴ)
    intro x m U hx hCol a1 b1 a2 b2
    rw [liftA_conj_ZA_E01_apply]
    by_cases hbb : b1 = 0 ∧ b2 = 1
    · rw [if_pos hbb, if_pos hbb]
      rw [Finset.sum_eq_single x]
      · rw [hCol a1 m 0, hCol a2 m 0, hCol a1 m 1, hCol a2 m 1]
        simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          matZ2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · intro z _ hzx
        rw [hRowZ_loc x hx m U hCol a1 0 z hzx, hRowZ_loc x hx m U hCol a1 1 z hzx]; simp
      · simp
    · rw [if_neg hbb, if_neg hbb]

/-- **Law O-5 (Cross-Site Split-Set & Sign Invariance via Super-Nova SN-1 + `det(R_0) ≠ 0`):**
For ANY `siteA` gate `g` (`IsR3SplitOrLocal g S_A`) and ANY `siteB` gate `h` (`IsR3SplitOrLocal h S_B`)
in `ctx.G`, on EVERY `siteB` split pair `(u_B, j_B) → (n0, n1)` of `h`:
1. `u_B` is a split output of `g` iff `j_B` is a split output of `g` (neither can be a split output
   while the other is a local output!), AND
2. `u_B` and `j_B` CANNOT be opposite outputs `(m0, m1)` of any `siteA` split pair of `g`!
(Uses ZERO `|c₀| ≥ 3` — pure Super-Nova SN-1 + `det(diagBlockB0 ω) ≠ 0`!) -/
theorem b2r3_3b3_crossSite_splitSet_invariance [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEqB : ∀ a c : Qubit, ctx.ω.matrix (a, 0) (c, 0) = ctx.ω.matrix (a, 1) (c, 1))
    (hDetB : (diagBlockB0 ctx.ω.matrix).det ≠ 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (S_A : Set (Bus B)) (hSA : IsR3SplitOrLocal g S_A)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G)
    (uB jB n0 n1 : Bus B) (cB : Qubit) (a0 a1 b0 b1 : ℂ)
    (hjuB : jB ≠ uB) (hn : n0 ≠ n1)
    (ha0 : a0 * star a0 = 1) (ha1 : a1 * star a1 = 1) (hb0 : b0 * star b0 = 1) (hb1 : b1 * star b1 = 1)
    (hOppB : star b1 * a1 = -(star b0 * a0))
    (hHU0 : ∀ b k, h (b, k) (0, uB) = if b = cB ∧ k = n0 then a0 else 0)
    (hHU1 : ∀ b k, h (b, k) (1, uB) = if b = cB ∧ k = n1 then a1 else 0)
    (hHJ0 : ∀ b k, h (b, k) (0, jB) = if b = 1 - cB ∧ k = n0 then b0 else 0)
    (hHJ1 : ∀ b k, h (b, k) (1, jB) = if b = 1 - cB ∧ k = n1 then b1 else 0) :
    -- (1) Cannot have one in S_A_out(g) and the other a local output of g
    (∀ (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
      j ≠ u → m0 ≠ m1 →
      φ0 * star φ0 = 1 → φ1 * star φ1 = 1 → ψ0 * star ψ0 = 1 → ψ1 * star ψ1 = 1 →
      (∀ b k, g (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0) →
      (∀ b k, g (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0) →
      (∀ b k, g (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0) →
      (∀ b k, g (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0) →
      ∀ (x : Bus B) (U : QMat), x ∉ S_A → U * Uᴴ = 1 →
        (∀ c k a, g (c, k) (a, x) = if k = jB then U c a else 0) →
        uB ≠ m0 ∧ uB ≠ m1) ∧
    -- (2) Cannot have uB = m0 and jB = m1 (opposite outputs of a siteA split pair)
    (∀ (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
      j ≠ u → m0 ≠ m1 →
      φ0 * star φ0 = 1 → φ1 * star φ1 = 1 → ψ0 * star ψ0 = 1 → ψ1 * star ψ1 = 1 →
      (∀ b k, g (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0) →
      (∀ b k, g (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0) →
      (∀ b k, g (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0) →
      (∀ b k, g (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0) →
      ¬ (uB = m0 ∧ jB = m1)) := by
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hhr : h * hᴴ = 1 := mul_eq_one_comm.mp (localLiftB_unitary_left h (ctx.hG_unit _ hh).1)
  let Og : Gate B := localLiftA g * ((matZ2 ⊗ₖ matE01) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g)ᴴ
  let V : Gate B := localLiftB h * Og * (localLiftB h)ᴴ
  have hOg_in : InSignedPacketSpan ctx Og :=
    InSignedPacketSpan.conj_adj hg (InSignedPacketSpan.matter (matZ2 ⊗ₖ matE01))
  have hV_in : InSignedPacketSpan ctx V := InSignedPacketSpan.conj_adj hh hOg_in
  have hBusDiag := liftA_conj_ZA_E01_busDiag g hgr S_A hSA
  -- Helper: row saturation on h at n0, n1
  have hRowH : ∀ b m a y, (m = n0 ∨ m = n1) → y ≠ uB → y ≠ jB → h (b, m) (a, y) = 0 := by
    intro b m a y hm' hyu hyj
    have hUnitHit : ∃ z₀ : Qubit × Bus B, (z₀.2 = uB ∨ z₀.2 = jB) ∧
        h (b, m) z₀ * star (h (b, m) z₀) = 1 := by
      rcases hm' with rfl | rfl
      · rcases qubit_eq_or_one_sub cB b with rfl | rfl
        · exact ⟨(0, uB), Or.inl rfl, by rw [hHU0, if_pos ⟨rfl, rfl⟩]; exact ha0⟩
        · exact ⟨(0, jB), Or.inr rfl, by rw [hHJ0, if_pos ⟨rfl, rfl⟩]; exact hb0⟩
      · rcases qubit_eq_or_one_sub cB b with rfl | rfl
        · exact ⟨(1, uB), Or.inl rfl, by rw [hHU1, if_pos ⟨rfl, rfl⟩]; exact ha1⟩
        · exact ⟨(1, jB), Or.inr rfl, by rw [hHJ1, if_pos ⟨rfl, rfl⟩]; exact hb1⟩
    obtain ⟨z₀, hz₀, hNorm1⟩ := hUnitHit
    have hRowNorm : ∑ w : Qubit × Bus B, h (b, m) w * star (h (b, m) w) = 1 := by
      have h1 := congrFun (congrFun hhr (b, m)) (b, m)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hNorm1] at hRowNorm
    have hRest0 : ∑ w ∈ Finset.univ.erase z₀, (h (b, m) w * star (h (b, m) w)).re = 0 := by
      have h1 : ∑ w ∈ Finset.univ.erase z₀, h (b, m) w * star (h (b, m) w) = 0 :=
        add_left_cancel (hRowNorm.trans (add_zero 1).symm)
      simpa using congrArg Complex.re h1
    have hnn : ∀ w ∈ Finset.univ.erase z₀, 0 ≤ (h (b, m) w * star (h (b, m) w)).re := fun w _ => by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add]; nlinarith
    have hne : (a, y) ≠ z₀ := fun he => by
      have h2 : y = z₀.2 := congrArg Prod.snd he
      rcases hz₀ with h' | h'
      · exact hyu (h2.trans h')
      · exact hyj (h2.trans h')
    have hTerm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hRest0 (a, y)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add] at hTerm
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  -- Helper: compute V ((a1, b1), x) ((a2, b2), y) for bus-diagonal Og with b1=0, b2=1 only!
  have hV_apply : ∀ a1 b1 a2 b2 : Qubit, ∀ x y : Bus B,
      V ((a1, b1), x) ((a2, b2), y) =
      ∑ z : Bus B, h (b1, x) (0, z) * Og ((a1, 0), z) ((a2, 1), z) * star (h (b2, y) (1, z)) := by
    intro a1 b1 a2 b2 x y
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hIn (c2 d2 : Qubit) (z2 : Bus B) :
        (∑ p : Whole (Bus B),
          localLiftB h ((a1, b1), x) p * Og p ((c2, d2), z2)) =
        if d2 = 1 then h (b1, x) (0, z2) * Og ((a1, 0), z2) ((c2, 1), z2) else 0 := by
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single z2]
          · simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, ↓reduceIte]
            rcases qubit_cases d2 with rfl | rfl
            · rw [if_neg zero_ne_one]; simp [Og, liftA_conj_ZA_E01_apply]
            · simp
          · intro z1 _ hz1; dsimp only [Og]; rw [hBusDiag.1 z1 z2 hz1]; simp
          · simp
        · intro d1 _ hd1
          refine Finset.sum_eq_zero fun z1 _ => ?_
          have h0 : Og ((a1, d1), z1) ((c2, d2), z2) = 0 := by
            simp only [Og, liftA_conj_ZA_E01_apply]; simp [hd1]
          rw [h0, mul_zero]
        · simp
      · intro c1 _ hc1
        refine Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun z1 _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Ne.symm hc1]
      · simp
    simp_rw [hIn]
    rw [Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single 1]
      · refine Finset.sum_congr rfl fun z _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftB_apply]
      · intro d2 _ hd2; refine Finset.sum_eq_zero fun z _ => by simp [hd2]
      · simp
    · intro c2 _ hc2
      refine Finset.sum_eq_zero fun d2 _ => Finset.sum_eq_zero fun z _ => by
        simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Ne.symm hc2]
    · simp
  -- (n1, n0) block of V is IDENTICALLY ZERO!
  have hV_n1_n0 : compressedObservable ctx.ω.matrix V n1 n0 = 0 := by
    have hBlk : columnBlock V n1 n0 = 0 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      change V ((a1, b1), n1) ((a2, b2), n0) = 0
      rw [hV_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzu : z = uB
      · subst hzu; rw [hHU0, if_neg (fun hp => hn hp.2.symm), zero_mul, zero_mul]
      · by_cases hzj : z = jB
        · subst hzj; rw [hHJ0, if_neg (fun hp => hn hp.2.symm), zero_mul, zero_mul]
        · rw [hRowH b1 n1 0 z (Or.inr rfl) hzu hzj, zero_mul, zero_mul]
    simp [compressedObservable, hBlk]
  -- Hence by Law SN-1, CO(V) n0 n1 = 0!
  have hV_n0_n1 : compressedObservable ctx.ω.matrix V n0 n1 = 0 := by
    by_contra hNz
    exact b2r3_3b3_superNova_asym_false ctx H hH hDiag hNe hKern V hV_in n0 n1 hn hNz hV_n1_n0
  -- Evaluate CO(V) n0 n1 = (a0 * star a1) * (Tr(R0 * Du) - Tr(R0 * Dj))!
  let Du : QMat := Matrix.of fun a1 a2 => Og ((a1, 0), uB) ((a2, 1), uB)
  let Dj : QMat := Matrix.of fun a1 a2 => Og ((a1, 0), jB) ((a2, 1), jB)
  have hEval : compressedObservable ctx.ω.matrix V n0 n1 =
      (a0 * star a1) * ((diagBlockB0 ctx.ω.matrix * Du).trace - (diagBlockB0 ctx.ω.matrix * Dj).trace) := by
    have hOpp2 : b0 * star b1 = -(a0 * star a1) := phase_opp_swap ha1 hb0 hOppB
    have hV_blk (p1 q1 p2 q2 : Qubit) :
        V ((p1, q1), n0) ((p2, q2), n1) =
        if q1 = cB ∧ q2 = cB then (a0 * star a1) * Du p1 p2
        else if q1 = 1 - cB ∧ q2 = 1 - cB then -(a0 * star a1) * Dj p1 p2
        else 0 := by
      rw [hV_apply]
      have hSum : (∑ z : Bus B, h (q1, n0) (0, z) * Og ((p1, 0), z) ((p2, 1), z) * star (h (q2, n1) (1, z))) =
          h (q1, n0) (0, uB) * Og ((p1, 0), uB) ((p2, 1), uB) * star (h (q2, n1) (1, uB)) +
          h (q1, n0) (0, jB) * Og ((p1, 0), jB) ((p2, 1), jB) * star (h (q2, n1) (1, jB)) := by
        rw [← Finset.sum_subset (s₁ := ({uB, jB} : Finset (Bus B))) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hjuB.symm]
        · intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rw [hRowH q1 n0 0 z (Or.inl rfl) hz.1 hz.2, zero_mul, zero_mul]
      rw [hSum, hHU0, hHU1, hHJ0, hHJ1]
      have hne : cB ≠ 1 - cB := qubit_ne_one_sub cB
      rcases qubit_eq_or_one_sub cB q1 with hq1 | hq1 <;>
        rcases qubit_eq_or_one_sub cB q2 with hq2 | hq2
      · rw [hq1, hq2]; simp [hne, Du]; ring
      · rw [hq1, hq2]; simp [hne, hne.symm]
      · rw [hq1, hq2]; simp [hne, hne.symm]
      · rw [hq1, hq2]; simp [hne.symm, Dj]
        change b0 * Og ((p1, 0), jB) ((p2, 1), jB) * star b1 =
          -(a0 * star a1 * Og ((p1, 0), jB) ((p2, 1), jB))
        calc b0 * Og ((p1, 0), jB) ((p2, 1), jB) * star b1
            = (b0 * star b1) * Og ((p1, 0), jB) ((p2, 1), jB) := by ring
          _ = -(a0 * star a1) * Og ((p1, 0), jB) ((p2, 1), jB) := by rw [hOpp2]
          _ = -(a0 * star a1 * Og ((p1, 0), jB) ((p2, 1), jB)) := by ring
    -- Expand compressedObservable = Tr(ω * columnBlock V n0 n1)
    simp only [compressedObservable, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      columnBlock, Matrix.of_apply, Fintype.sum_prod_type]
    have hRew (p2 q2 : Qubit) :
        (∑ p1 : Qubit, ∑ q1 : Qubit, ctx.ω.matrix (p2, q2) (p1, q1) * V ((p1, q1), n0) ((p2, q2), n1)) =
        if q2 = cB then (a0 * star a1) * ∑ p1 : Qubit, ctx.ω.matrix (p2, 0) (p1, 0) * Du p1 p2
        else -(a0 * star a1) * ∑ p1 : Qubit, ctx.ω.matrix (p2, 0) (p1, 0) * Dj p1 p2 := by
      rcases qubit_eq_or_one_sub cB q2 with hq2 | hq2
      · rw [hq2, if_pos rfl]
        have hne : cB ≠ 1 - cB := qubit_ne_one_sub cB
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_eq_single cB]
        · rw [hV_blk, if_pos ⟨rfl, rfl⟩]
          have hOm : ctx.ω.matrix (p2, cB) (p1, cB) = ctx.ω.matrix (p2, 0) (p1, 0) := by
            rcases qubit_cases cB with hc0 | hc1
            · rw [hc0]
            · rw [hc1]; exact (hEqB p2 p1).symm
          rw [hOm]; ring
        · intro q1 _ hq1; rw [hV_blk, if_neg (fun h => hq1 h.1), if_neg (fun h => hne h.2)]; ring
        · simp
      · have hne : 1 - cB ≠ cB := (qubit_ne_one_sub cB).symm
        rw [hq2, if_neg hne, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_eq_single (1 - cB)]
        · rw [hV_blk, if_neg (fun h => hne h.1), if_pos ⟨rfl, rfl⟩]
          have hOm : ctx.ω.matrix (p2, 1 - cB) (p1, 1 - cB) = ctx.ω.matrix (p2, 0) (p1, 0) := by
            rcases qubit_cases (1 - cB) with h0 | h1
            · rw [h0]
            · rw [h1]; exact (hEqB p2 p1).symm
          rw [hOm]; ring
        · intro q1 _ hq1; rw [hV_blk, if_neg (fun h => hne h.2), if_neg (fun h => hq1 h.1)]; ring
        · simp
    simp_rw [hRew]
    have hSumB (p2 : Qubit) :
        (∑ q2 : Qubit,
          if q2 = cB then (a0 * star a1) * ∑ p1 : Qubit, ctx.ω.matrix (p2, 0) (p1, 0) * Du p1 p2
          else -(a0 * star a1) * ∑ p1 : Qubit, ctx.ω.matrix (p2, 0) (p1, 0) * Dj p1 p2) =
        (a0 * star a1) * ((∑ p1 : Qubit, ctx.ω.matrix (p2, 0) (p1, 0) * Du p1 p2) -
          (∑ p1 : Qubit, ctx.ω.matrix (p2, 0) (p1, 0) * Dj p1 p2)) := by
      rcases qubit_cases cB with rfl | rfl <;> simp [Fin.sum_univ_two] <;> ring
    simp_rw [hSumB]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  rw [hEval] at hV_n0_n1
  have hPhaseNe : a0 * star a1 ≠ 0 :=
    mul_ne_zero (unit_mul_ne_zero ha0) (star_ne_zero.mpr (unit_mul_ne_zero ha1))
  have hTrEq : (diagBlockB0 ctx.ω.matrix * Du).trace = (diagBlockB0 ctx.ω.matrix * Dj).trace :=
    sub_eq_zero.mp ((mul_eq_zero.mp hV_n0_n1).resolve_left hPhaseNe)
  have hR0Pos : (diagBlockB0 ctx.ω.matrix).PosSemidef :=
    diagBlockB0_posSemidef ctx.ω.matrix ctx.ω.positive
  have hR0Tr : (diagBlockB0 ctx.ω.matrix).trace = (1 / 2 : ℂ) :=
    diagBlockB0_trace_eq_half ctx.ω.matrix ctx.ω.trace_one hEqB
  constructor
  · intro u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1 x U hx hUr hCol
    have hDjEq : Dj = U * matZ2 * Uᴴ := by
      ext p1 p2
      simp only [Dj, Og, Matrix.of_apply]
      rw [hBusDiag.2.2 x jB U hx hCol p1 0 p2 1, if_pos ⟨rfl, rfl⟩]
    have hLt := abs_trace_R0_conj_Z_lt_half (diagBlockB0 ctx.ω.matrix) hR0Pos hDetB hR0Tr U hUr
    rw [← hDjEq] at hLt
    constructor
    · intro hEq0; subst hEq0
      have hDu1 : Du = 1 := by
        ext p1 p2
        simp only [Du, Og, Matrix.of_apply, Matrix.one_apply]
        rw [(hBusDiag.2.1 u j uB m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1).1 p1 0 p2 1]
        simp
      rw [hDu1, Matrix.mul_one, hR0Tr] at hTrEq
      have hRe := congrArg Complex.re hTrEq
      simp only [one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat] at hRe
      norm_num at hRe
      rw [← hRe, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hLt
      linarith
    · intro hEq1; subst hEq1
      have hDuM1 : Du = -1 := by
        ext p1 p2
        simp only [Du, Og, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
        rw [(hBusDiag.2.1 u j m0 uB cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1).2 p1 0 p2 1]
        by_cases ha : p1 = p2 <;> simp [ha]
      rw [hDuM1, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg, hR0Tr] at hTrEq
      have hRe := congrArg Complex.re hTrEq
      simp only [Complex.neg_re, one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat] at hRe
      norm_num at hRe
      rw [← hRe, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hLt
      linarith
  · intro u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1 ⟨hEq0, hEq1⟩
    subst hEq0; subst hEq1
    have hDu1 : Du = 1 := by
      ext p1 p2
      simp only [Du, Og, Matrix.of_apply, Matrix.one_apply]
      rw [(hBusDiag.2.1 u j uB jB cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1).1 p1 0 p2 1]
      simp
    have hDjM1 : Dj = -1 := by
      ext p1 p2
      simp only [Dj, Og, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
      rw [(hBusDiag.2.1 u j uB jB cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1).2 p1 0 p2 1]
      by_cases ha : p1 = p2 <;> simp [ha]
    rw [hDu1, hDjM1, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg, hR0Tr] at hTrEq
    norm_num at hTrEq

/-! ### Section 2: 3-Probe Universal Monomiality Algebra (`Law M-3`) -/

/-- **Pure `2 × 2` Unitary 3-Probe Monomiality Theorem (ZERO Cancellation Loopholes):**
For ANY two `2 × 2` unitaries `V0, V1 ∈ U(2)`, if:
1. `V0ᴴ * V1` is diagonal (`(0, 1)` and `(1, 0)` entries vanish),
2. `V0 * V1ᴴ` is diagonal (`(0, 1)` entry vanishes), and
3. `star (V0 0 0) * V0 0 1 + star (V1 0 0) * V1 0 1 = 0`,
then BOTH `IsZNorm2 V0` and `IsZNorm2 V1`! -/
theorem b2r3_3b3_unitary_monomial_of_three_probes
    (V0 V1 : QMat) (hV0l : V0ᴴ * V0 = 1) (hV0r : V0 * V0ᴴ = 1)
    (_hV1l : V1ᴴ * V1 = 1) (hV1r : V1 * V1ᴴ = 1)
    (hP2_01 : (V0ᴴ * V1) 0 1 = 0) (hP2_10 : (V0ᴴ * V1) 1 0 = 0)
    (hP3_01 : (V0 * V1ᴴ) 0 1 = 0)
    (hEff : star (V0 0 0) * V0 0 1 + star (V1 0 0) * V1 0 1 = 0) :
    IsZNorm2 V0 ∧ IsZNorm2 V1 := by
  let α : ℂ := (V0ᴴ * V1) 0 0
  let β : ℂ := (V0ᴴ * V1) 1 1
  have hD : V0ᴴ * V1 = Matrix.of ![![α, 0], ![0, β]] := by
    ext a b
    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
    · rfl
    · exact hP2_01
    · exact hP2_10
    · rfl
  have hV1Eq : V1 = V0 * Matrix.of ![![α, 0], ![0, β]] := by
    calc V1 = (V0 * V0ᴴ) * V1 := by rw [hV0r, Matrix.one_mul]
      _ = V0 * (V0ᴴ * V1) := Matrix.mul_assoc V0 V0ᴴ V1
      _ = V0 * Matrix.of ![![α, 0], ![0, β]] := by rw [hD]
  have hV1_00 : V1 0 0 = V0 0 0 * α := by
    rw [hV1Eq]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hV1_01 : V1 0 1 = V0 0 1 * β := by
    rw [hV1Eq]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hV1_10 : V1 1 0 = V0 1 0 * α := by
    rw [hV1Eq]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hV1_11 : V1 1 1 = V0 1 1 * β := by
    rw [hV1Eq]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hα_unit : α * star α = 1 := by
    have hU : (V0ᴴ * V1) * (V0ᴴ * V1)ᴴ = 1 := by
      calc (V0ᴴ * V1) * (V0ᴴ * V1)ᴴ
          = V0ᴴ * (V1 * V1ᴴ) * V0 := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = V0ᴴ * V0 := by rw [hV1r, Matrix.mul_one]
        _ = 1 := hV0l
    have h00 := congrFun (congrFun hU 0) 0
    rw [hD] at h00
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h00
  have hMon_of_V0 : IsZNorm2 V0 → IsZNorm2 V1 := by
    intro hM
    rcases hM with ⟨h00, h11⟩ | ⟨h01, h10⟩
    · exact Or.inl ⟨by rw [hV1_00, h00, zero_mul], by rw [hV1_11, h11, zero_mul]⟩
    · exact Or.inr ⟨by rw [hV1_01, h01, zero_mul], by rw [hV1_10, h10, zero_mul]⟩
  -- Helper: any unitary V0 with V0 0 0 = 0 or V0 0 1 = 0 or V0 1 0 = 0 is IsZNorm2!
  have hZNorm_of_zero : V0 0 0 = 0 ∨ V0 0 1 = 0 ∨ V0 1 0 = 0 → IsZNorm2 V0 := by
    have hRow0 : V0 0 0 * star (V0 0 0) + V0 0 1 * star (V0 0 1) = 1 := by
      have h := congrFun (congrFun hV0r 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have hRow1 : V0 1 0 * star (V0 1 0) + V0 1 1 * star (V0 1 1) = 1 := by
      have h := congrFun (congrFun hV0r 1) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have hCol0 : star (V0 0 0) * V0 0 0 + star (V0 1 0) * V0 1 0 = 1 := by
      have h := congrFun (congrFun hV0l 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have hCol1 : star (V0 0 1) * V0 0 1 + star (V0 1 1) * V0 1 1 = 1 := by
      have h := congrFun (congrFun hV0l 1) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have hEq0 : ∀ z : ℂ, star z * z = 0 → z = 0 := fun z hz => by
      have hre := congrArg Complex.re hz
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
        sub_neg_eq_add, Complex.zero_re] at hre
      exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
    rintro (h00 | h01 | h10)
    · have h11 : V0 1 1 = 0 := by
        rw [h00, zero_mul, zero_add] at hRow0
        have h1 : star (V0 1 1) * V0 1 1 = 0 := by linear_combination hCol1 - hRow0
        exact hEq0 _ h1
      exact Or.inl ⟨h00, h11⟩
    · have h10 : V0 1 0 = 0 := by
        rw [h01, zero_mul, add_zero] at hRow0
        have h1 : star (V0 1 0) * V0 1 0 = 0 := by linear_combination hCol0 - hRow0
        exact hEq0 _ h1
      exact Or.inr ⟨h01, h10⟩
    · have h01 : V0 0 1 = 0 := by
        rw [h10, star_zero, zero_mul, add_zero] at hCol0
        have h1 : star (V0 0 1) * V0 0 1 = 0 := by linear_combination hRow0 - hCol0
        exact hEq0 _ h1
      exact Or.inr ⟨h01, h10⟩
  -- Compute (V0 * V1ᴴ) 0 1 = (star α - star β) * V0 0 0 * star (V0 1 0)
  have hP3_exp : (star α - star β) * (V0 0 0 * star (V0 1 0)) = 0 := by
    have h01_orth : V0 0 0 * star (V0 1 0) + V0 0 1 * star (V0 1 1) = 0 := by
      have h := congrFun (congrFun hV0r 0) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have hProd : (V0 * V1ᴴ) 0 1 =
        V0 0 0 * star (V0 1 0) * star α + V0 0 1 * star (V0 1 1) * star β := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hV1_10, hV1_11,
        star_mul]
      ring
    rw [hProd] at hP3_01
    linear_combination hP3_01 - star β * h01_orth
  have hV0_mon : IsZNorm2 V0 := by
    by_cases hαβ : α = β
    · have hEff2 : 2 * (star (V0 0 0) * V0 0 1) = 0 := by
        rw [hV1_00, hV1_01, ← hαβ, star_mul] at hEff
        have h1 : star α * α = 1 := by simpa [mul_comm] using hα_unit
        linear_combination hEff - (star (V0 0 0) * V0 0 1) * h1
      have hProd0 : star (V0 0 0) * V0 0 1 = 0 :=
        (mul_eq_zero.mp hEff2).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hProd0 with h00s | h01
      · exact hZNorm_of_zero (Or.inl (star_eq_zero.mp h00s))
      · exact hZNorm_of_zero (Or.inr (Or.inl h01))
    · have hStarNe : star α - star β ≠ 0 := by
        intro hsub
        have hEq : star α = star β := sub_eq_zero.mp hsub
        exact hαβ (star_injective hEq)
      have hProd0 : V0 0 0 * star (V0 1 0) = 0 := (mul_eq_zero.mp hP3_exp).resolve_left hStarNe
      rcases mul_eq_zero.mp hProd0 with h00 | h10s
      · exact hZNorm_of_zero (Or.inl h00)
      · exact hZNorm_of_zero (Or.inr (Or.inr (star_eq_zero.mp h10s)))
  exact ⟨hV0_mon, hMon_of_V0 hV0_mon⟩

/-! ### Section 3: Decoupled `OffA + OffB` `DiagZero` Theorem (`IsDecoupledMonomialGauge w`) -/

/-- Alice-off-diagonal subspace in frame `U`: every `(a, b1), (a, b2)` diagonal Alice entry of
`(U ⊗ 1)ᴴ * M * (U ⊗ 1)` vanishes identically. Completely invariant under ARBITRARY `siteB` local
unitaries `1 ⊗ V`! -/
def IsOffA (U : QMat) (M : PMat) : Prop :=
  ∀ a b1 b2 : Qubit, ((U ⊗ₖ (1 : QMat))ᴴ * M * (U ⊗ₖ (1 : QMat))) (a, b1) (a, b2) = 0

/-- Bob-off-diagonal subspace in frame `V`: every `(a1, b), (a2, b)` diagonal Bob entry of
`(1 ⊗ V)ᴴ * M * (1 ⊗ V)` vanishes identically. Completely invariant under ARBITRARY `siteA` local
unitaries `U ⊗ 1`! -/
def IsOffB (V : QMat) (M : PMat) : Prop :=
  ∀ b a1 a2 : Qubit, (((1 : QMat) ⊗ₖ V)ᴴ * M * ((1 : QMat) ⊗ₖ V)) (a1, b) (a2, b) = 0

/-- **Decoupled Per-Site Monomial Gauge (`IsDecoupledMonomialGauge w`):**
Strictly generalizes `#239`'s coupled `IsConsistentMonomialGauge w` by tracking Alice frames `UA`
ONLY on an Alice-active set `RA ⊆ Bus B` and Bob frames `VB` ONLY on a Bob-active set `RB ⊆ Bus B`,
with ZERO constraint on `siteB` locals outside `RB` (closing `C-H` immediately!) and ZERO
constraint on `siteA` locals outside `RA`! -/
def IsDecoupledMonomialGauge (w : List (LocalLetter B)) : Prop :=
  ∃ (RA RB : Set (Bus B)) (UA VB : Bus B → QMat),
    (∀ k, (UA k)ᴴ * UA k = 1 ∧ UA k * (UA k)ᴴ = 1 ∧ (VB k)ᴴ * VB k = 1 ∧ VB k * (VB k)ᴴ = 1) ∧
    (∀ g, LocalLetter.siteA g ∈ w → ∃ S : Set (Bus B), IsR3SplitOrLocal g S ∧
      (∀ x, x ∉ S → ∀ m U, (∀ c k a, g (c, k) (a, x) = if k = m then U c a else 0) →
        (x ∈ RA → m ∈ RA ∧ IsZNorm2 ((UA m)ᴴ * U * UA x)) ∧
        (x ∈ RB → m ∈ RB ∧ IsZNorm2 ((VB m)ᴴ * VB x))) ∧
      (∀ u, u ∈ S → ∀ j c m0 m1 φ0 φ1 ψ0 ψ1,
        (∀ b k, g (b, k) (0, u) = if b = c ∧ k = m0 then φ0 else 0) →
        (∀ b k, g (b, k) (1, u) = if b = c ∧ k = m1 then φ1 else 0) →
        (∀ b k, g (b, k) (0, j) = if b = 1 - c ∧ k = m0 then ψ0 else 0) →
        (∀ b k, g (b, k) (1, j) = if b = 1 - c ∧ k = m1 then ψ1 else 0) →
        m0 ∈ RA ∧ m1 ∈ RA ∧
        IsZNorm2 (UA m0) ∧ IsZNorm2 (UA m1) ∧
        (u ∈ RA → IsZNorm2 (UA u)) ∧ (j ∈ RA → IsZNorm2 (UA j)) ∧
        (u ∈ RB → m0 ∈ RB ∧ m1 ∈ RB ∧ IsZNorm2 ((VB m0)ᴴ * VB u) ∧ IsZNorm2 ((VB m1)ᴴ * VB u)) ∧
        (j ∈ RB → m0 ∈ RB ∧ m1 ∈ RB ∧ IsZNorm2 ((VB m0)ᴴ * VB j) ∧ IsZNorm2 ((VB m1)ᴴ * VB j)))) ∧
    (∀ h, LocalLetter.siteB h ∈ w → ∃ S : Set (Bus B), IsR3SplitOrLocal h S ∧
      (∀ x, x ∉ S → ∀ m V, (∀ c k a, h (c, k) (a, x) = if k = m then V c a else 0) →
        (x ∈ RB → m ∈ RB ∧ IsZNorm2 ((VB m)ᴴ * V * VB x)) ∧
        (x ∈ RA → m ∈ RA ∧ IsZNorm2 ((UA m)ᴴ * UA x))) ∧
      (∀ u, u ∈ S → ∀ j c m0 m1 φ0 φ1 ψ0 ψ1,
        (∀ b k, h (b, k) (0, u) = if b = c ∧ k = m0 then φ0 else 0) →
        (∀ b k, h (b, k) (1, u) = if b = c ∧ k = m1 then φ1 else 0) →
        (∀ b k, h (b, k) (0, j) = if b = 1 - c ∧ k = m0 then ψ0 else 0) →
        (∀ b k, h (b, k) (1, j) = if b = 1 - c ∧ k = m1 then ψ1 else 0) →
        m0 ∈ RB ∧ m1 ∈ RB ∧
        IsZNorm2 (VB m0) ∧ IsZNorm2 (VB m1) ∧
        (u ∈ RB → IsZNorm2 (VB u)) ∧ (j ∈ RB → IsZNorm2 (VB j)) ∧
        (u ∈ RA → m0 ∈ RA ∧ m1 ∈ RA ∧ IsZNorm2 ((UA m0)ᴴ * UA u) ∧ IsZNorm2 ((UA m1)ᴴ * UA u)) ∧
        (j ∈ RA → m0 ∈ RA ∧ m1 ∈ RA ∧ IsZNorm2 ((UA m0)ᴴ * UA j) ∧ IsZNorm2 ((UA m1)ᴴ * UA j))))

private lemma isOffA_trace_zero (U : QMat) (hUr : U * Uᴴ = 1) (M : PMat) (hM : IsOffA U M) :
    M.trace = 0 := by
  have hU1 : (U ⊗ₖ (1 : QMat)) * (U ⊗ₖ (1 : QMat))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUr, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.one_kronecker_one]
  calc M.trace
      = (M * ((U ⊗ₖ (1 : QMat)) * (U ⊗ₖ (1 : QMat))ᴴ)).trace := by rw [hU1, Matrix.mul_one]
    _ = ((U ⊗ₖ (1 : QMat))ᴴ * M * (U ⊗ₖ (1 : QMat))).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ∑ q : Path, ((U ⊗ₖ (1 : QMat))ᴴ * M * (U ⊗ₖ (1 : QMat))) q q := rfl
    _ = 0 := Finset.sum_eq_zero fun ⟨a, b⟩ _ => hM a b b

private lemma isOffB_trace_zero (V : QMat) (hVr : V * Vᴴ = 1) (M : PMat) (hM : IsOffB V M) :
    M.trace = 0 := by
  have hV1 : ((1 : QMat) ⊗ₖ V) * ((1 : QMat) ⊗ₖ V)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVr, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.one_kronecker_one]
  calc M.trace
      = (M * (((1 : QMat) ⊗ₖ V) * ((1 : QMat) ⊗ₖ V)ᴴ)).trace := by rw [hV1, Matrix.mul_one]
    _ = (((1 : QMat) ⊗ₖ V)ᴴ * M * ((1 : QMat) ⊗ₖ V)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ∑ q : Path, (((1 : QMat) ⊗ₖ V)ᴴ * M * ((1 : QMat) ⊗ₖ V)) q q := rfl
    _ = 0 := Finset.sum_eq_zero fun ⟨a, b⟩ _ => hM b a a

private lemma isOffA_conj_monomial (U W : QMat) (M : PMat) (hM : IsOffA U M) (hW : IsZNorm2 W) :
    IsOffA (U * W) M := by
  intro a b1 b2
  have hEq : ((U * W) ⊗ₖ (1 : QMat))ᴴ * M * ((U * W) ⊗ₖ (1 : QMat)) =
      (W ⊗ₖ (1 : QMat))ᴴ * ((U ⊗ₖ (1 : QMat))ᴴ * M * (U ⊗ₖ (1 : QMat))) * (W ⊗ₖ (1 : QMat)) := by
    have h1 : (U * W) ⊗ₖ (1 : QMat) = (U ⊗ₖ (1 : QMat)) * (W ⊗ₖ (1 : QMat)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hEq]
  let N : PMat := (U ⊗ₖ (1 : QMat))ᴴ * M * (U ⊗ₖ (1 : QMat))
  change ((W ⊗ₖ (1 : QMat))ᴴ * N * (W ⊗ₖ (1 : QMat))) (a, b1) (a, b2) = 0
  have hN0 : ∀ x y1 y2, N (x, y1) (x, y2) = 0 := hM
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single b2]
  · simp only [↓reduceIte, mul_one]
    have hIn (x : Qubit) :
        (∑ p1 : Qubit, ∑ p2 : Qubit,
          star (W p1 a * if p2 = b1 then (1 : ℂ) else 0) * N (p1, p2) (x, b2)) =
        ∑ p1 : Qubit, star (W p1 a) * N (p1, b1) (x, b2) := by
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_eq_single b1]
      · simp
      · intro p2 _ hp2; simp [hp2]
      · simp
    simp_rw [hIn]
    rcases hW with ⟨h00, h11⟩ | ⟨h01, h10⟩
    · rcases qubit_cases a with rfl | rfl <;> simp [Fin.sum_univ_two, h00, h11, hN0]
    · rcases qubit_cases a with rfl | rfl <;> simp [Fin.sum_univ_two, h01, h10, hN0]
  · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
  · simp

private lemma isOffB_conj_monomial (V W : QMat) (M : PMat) (hM : IsOffB V M) (hW : IsZNorm2 W) :
    IsOffB (V * W) M := by
  intro b a1 a2
  have hEq : ((1 : QMat) ⊗ₖ (V * W))ᴴ * M * ((1 : QMat) ⊗ₖ (V * W)) =
      ((1 : QMat) ⊗ₖ W)ᴴ * (((1 : QMat) ⊗ₖ V)ᴴ * M * ((1 : QMat) ⊗ₖ V)) * ((1 : QMat) ⊗ₖ W) := by
    have h1 : (1 : QMat) ⊗ₖ (V * W) = ((1 : QMat) ⊗ₖ V) * ((1 : QMat) ⊗ₖ W) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hEq]
  let N : PMat := ((1 : QMat) ⊗ₖ V)ᴴ * M * ((1 : QMat) ⊗ₖ V)
  change (((1 : QMat) ⊗ₖ W)ᴴ * N * ((1 : QMat) ⊗ₖ W)) (a1, b) (a2, b) = 0
  have hN0 : ∀ y x1 x2, N (x1, y) (x2, y) = 0 := hM
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a2]
  · simp only [↓reduceIte, one_mul]
    have hIn (y : Qubit) :
        (∑ p1 : Qubit, ∑ p2 : Qubit,
          star ((if p1 = a1 then (1 : ℂ) else 0) * W p2 b) * N (p1, p2) (a2, y)) =
        ∑ p2 : Qubit, star (W p2 b) * N (a1, p2) (a2, y) := by
      rw [Finset.sum_eq_single a1]
      · refine Finset.sum_congr rfl fun p2 _ => by simp
      · intro p1 _ hp1; refine Finset.sum_eq_zero fun p2 _ => by simp [hp1]
      · simp
    simp_rw [hIn]
    rcases hW with ⟨h00, h11⟩ | ⟨h01, h10⟩
    · rcases qubit_cases b with rfl | rfl <;> simp [Fin.sum_univ_two, h00, h11, hN0]
    · rcases qubit_cases b with rfl | rfl <;> simp [Fin.sum_univ_two, h01, h10, hN0]
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
  · simp

private lemma isOffA_conj_localA (U U1 U2 : QMat) (M : PMat) (hM : IsOffA U1 M)
    (hU1l : U1ᴴ * U1 = 1) (hZ : IsZNorm2 (U2ᴴ * U * U1)) :
    IsOffA U2 ((U ⊗ₖ (1 : QMat)) * M * (U ⊗ₖ (1 : QMat))ᴴ) := by
  have h1 : IsOffA (U1 * (U2ᴴ * U * U1)ᴴ) M := by
    have hZh : IsZNorm2 (U2ᴴ * U * U1)ᴴ := by
      rcases hZ with ⟨h00, h11⟩ | ⟨h01, h10⟩
      · exact Or.inl ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩
      · exact Or.inr ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩
    exact isOffA_conj_monomial U1 _ M hM hZh
  have hEqMat : U1 * (U2ᴴ * U * U1)ᴴ = Uᴴ * U2 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U1 U1ᴴ, mul_eq_one_comm.mp hU1l, Matrix.one_mul]
  rw [hEqMat] at h1
  intro a b1 b2
  have hProd : (U2 ⊗ₖ (1 : QMat))ᴴ * ((U ⊗ₖ (1 : QMat)) * M * (U ⊗ₖ (1 : QMat))ᴴ) * (U2 ⊗ₖ (1 : QMat)) =
      ((Uᴴ * U2) ⊗ₖ (1 : QMat))ᴴ * M * ((Uᴴ * U2) ⊗ₖ (1 : QMat)) := by
    have hL : (U2 ⊗ₖ (1 : QMat))ᴴ * (U ⊗ₖ (1 : QMat)) = ((Uᴴ * U2) ⊗ₖ (1 : QMat))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one, Matrix.mul_one]
    have hR : (U ⊗ₖ (1 : QMat))ᴴ * (U2 ⊗ₖ (1 : QMat)) = (Uᴴ * U2) ⊗ₖ (1 : QMat) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul]
    calc (U2 ⊗ₖ (1 : QMat))ᴴ * ((U ⊗ₖ (1 : QMat)) * M * (U ⊗ₖ (1 : QMat))ᴴ) * (U2 ⊗ₖ (1 : QMat))
        = ((U2 ⊗ₖ (1 : QMat))ᴴ * (U ⊗ₖ (1 : QMat))) * M * ((U ⊗ₖ (1 : QMat))ᴴ * (U2 ⊗ₖ (1 : QMat))) := by
          simp only [Matrix.mul_assoc]
      _ = ((Uᴴ * U2) ⊗ₖ (1 : QMat))ᴴ * M * ((Uᴴ * U2) ⊗ₖ (1 : QMat)) := by rw [hL, hR]
  rw [hProd]
  exact h1 a b1 b2

private lemma isOffB_conj_localB (V V1 V2 : QMat) (M : PMat) (hM : IsOffB V1 M)
    (hV1l : V1ᴴ * V1 = 1) (hZ : IsZNorm2 (V2ᴴ * V * V1)) :
    IsOffB V2 (((1 : QMat) ⊗ₖ V) * M * ((1 : QMat) ⊗ₖ V)ᴴ) := by
  have h1 : IsOffB (V1 * (V2ᴴ * V * V1)ᴴ) M := by
    have hZh : IsZNorm2 (V2ᴴ * V * V1)ᴴ := by
      rcases hZ with ⟨h00, h11⟩ | ⟨h01, h10⟩
      · exact Or.inl ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩
      · exact Or.inr ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩
    exact isOffB_conj_monomial V1 _ M hM hZh
  have hEqMat : V1 * (V2ᴴ * V * V1)ᴴ = Vᴴ * V2 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V1 V1ᴴ, mul_eq_one_comm.mp hV1l, Matrix.one_mul]
  rw [hEqMat] at h1
  intro b a1 a2
  have hProd : ((1 : QMat) ⊗ₖ V2)ᴴ * (((1 : QMat) ⊗ₖ V) * M * ((1 : QMat) ⊗ₖ V)ᴴ) * ((1 : QMat) ⊗ₖ V2) =
      ((1 : QMat) ⊗ₖ (Vᴴ * V2))ᴴ * M * ((1 : QMat) ⊗ₖ (Vᴴ * V2)) := by
    have hL : ((1 : QMat) ⊗ₖ V2)ᴴ * ((1 : QMat) ⊗ₖ V) = ((1 : QMat) ⊗ₖ (Vᴴ * V2))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one, Matrix.mul_one]
    have hR : ((1 : QMat) ⊗ₖ V)ᴴ * ((1 : QMat) ⊗ₖ V2) = (1 : QMat) ⊗ₖ (Vᴴ * V2) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul]
    calc ((1 : QMat) ⊗ₖ V2)ᴴ * (((1 : QMat) ⊗ₖ V) * M * ((1 : QMat) ⊗ₖ V)ᴴ) * ((1 : QMat) ⊗ₖ V2)
        = (((1 : QMat) ⊗ₖ V2)ᴴ * ((1 : QMat) ⊗ₖ V)) * M * (((1 : QMat) ⊗ₖ V)ᴴ * ((1 : QMat) ⊗ₖ V2)) := by
          simp only [Matrix.mul_assoc]
      _ = ((1 : QMat) ⊗ₖ (Vᴴ * V2))ᴴ * M * ((1 : QMat) ⊗ₖ (Vᴴ * V2)) := by rw [hL, hR]
  rw [hProd]
  exact h1 b a1 a2

private lemma isOffA_conj_localB_any (U1 U2 V : QMat) (M : PMat) (hM : IsOffA U1 M)
    (hU1l : U1ᴴ * U1 = 1) (hZ : IsZNorm2 (U2ᴴ * U1)) :
    IsOffA U2 (((1 : QMat) ⊗ₖ V) * M * ((1 : QMat) ⊗ₖ V)ᴴ) := by
  have hU2 : IsOffA U2 M := by
    have h1 := isOffA_conj_monomial U1 (U2ᴴ * U1)ᴴ M hM (by
      rcases hZ with ⟨h00, h11⟩ | ⟨h01, h10⟩
      · exact Or.inl ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩
      · exact Or.inr ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩)
    have hEq : U1 * (U2ᴴ * U1)ᴴ = U2 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp hU1l, Matrix.one_mul]
    rwa [hEq] at h1
  intro a b1 b2
  -- (U2 ⊗ 1)ᴴ * (1 ⊗ V) * M * (1 ⊗ V)ᴴ * (U2 ⊗ 1) = (1 ⊗ V) * ((U2 ⊗ 1)ᴴ * M * (U2 ⊗ 1)) * (1 ⊗ V)ᴴ!
  have hComm : (U2 ⊗ₖ (1 : QMat))ᴴ * (((1 : QMat) ⊗ₖ V) * M * ((1 : QMat) ⊗ₖ V)ᴴ) * (U2 ⊗ₖ (1 : QMat)) =
      ((1 : QMat) ⊗ₖ V) * ((U2 ⊗ₖ (1 : QMat))ᴴ * M * (U2 ⊗ₖ (1 : QMat))) * ((1 : QMat) ⊗ₖ V)ᴴ := by
    have hL : (U2 ⊗ₖ (1 : QMat))ᴴ * ((1 : QMat) ⊗ₖ V) = ((1 : QMat) ⊗ₖ V) * (U2 ⊗ₖ (1 : QMat))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    have hR : ((1 : QMat) ⊗ₖ V)ᴴ * (U2 ⊗ₖ (1 : QMat)) = (U2 ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ V)ᴴ := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    calc (U2 ⊗ₖ (1 : QMat))ᴴ * (((1 : QMat) ⊗ₖ V) * M * ((1 : QMat) ⊗ₖ V)ᴴ) * (U2 ⊗ₖ (1 : QMat))
        = ((U2 ⊗ₖ (1 : QMat))ᴴ * ((1 : QMat) ⊗ₖ V)) * M * (((1 : QMat) ⊗ₖ V)ᴴ * (U2 ⊗ₖ (1 : QMat))) := by
          simp only [Matrix.mul_assoc]
      _ = ((1 : QMat) ⊗ₖ V) * (U2 ⊗ₖ (1 : QMat))ᴴ * M * ((U2 ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ V)ᴴ) := by
          rw [hL, hR]
      _ = ((1 : QMat) ⊗ₖ V) * ((U2 ⊗ₖ (1 : QMat))ᴴ * M * (U2 ⊗ₖ (1 : QMat))) * ((1 : QMat) ⊗ₖ V)ᴴ := by
          simp only [Matrix.mul_assoc]
  rw [hComm]
  let N := (U2 ⊗ₖ (1 : QMat))ᴴ * M * (U2 ⊗ₖ (1 : QMat))
  change (((1 : QMat) ⊗ₖ V) * N * ((1 : QMat) ⊗ₖ V)ᴴ) (a, b1) (a, b2) = 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hxa : x = a
  · subst x
    have hIn : (∑ p1 : Qubit, ∑ p2 : Qubit,
        ((if a = p1 then (1 : ℂ) else 0) * V b1 p2) * N (p1, p2) (a, y)) = 0 := by
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_eq_zero fun p2 _ => by dsimp only [N]; rw [hU2 a p2 y, mul_zero]
      · intro p1 _ hp1; refine Finset.sum_eq_zero fun p2 _ => by simp [Ne.symm hp1]
      · simp
    rw [hIn, zero_mul]
  · simp [Ne.symm hxa]

private lemma isOffB_conj_localA_any (V1 V2 U : QMat) (M : PMat) (hM : IsOffB V1 M)
    (hV1l : V1ᴴ * V1 = 1) (hZ : IsZNorm2 (V2ᴴ * V1)) :
    IsOffB V2 ((U ⊗ₖ (1 : QMat)) * M * (U ⊗ₖ (1 : QMat))ᴴ) := by
  have hV2 : IsOffB V2 M := by
    have h1 := isOffB_conj_monomial V1 (V2ᴴ * V1)ᴴ M hM (by
      rcases hZ with ⟨h00, h11⟩ | ⟨h01, h10⟩
      · exact Or.inl ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩
      · exact Or.inr ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩)
    have hEq : V1 * (V2ᴴ * V1)ᴴ = V2 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp hV1l, Matrix.one_mul]
    rwa [hEq] at h1
  intro b a1 a2
  have hComm : ((1 : QMat) ⊗ₖ V2)ᴴ * ((U ⊗ₖ (1 : QMat)) * M * (U ⊗ₖ (1 : QMat))ᴴ) * ((1 : QMat) ⊗ₖ V2) =
      (U ⊗ₖ (1 : QMat)) * (((1 : QMat) ⊗ₖ V2)ᴴ * M * ((1 : QMat) ⊗ₖ V2)) * (U ⊗ₖ (1 : QMat))ᴴ := by
    have hL : ((1 : QMat) ⊗ₖ V2)ᴴ * (U ⊗ₖ (1 : QMat)) = (U ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ V2)ᴴ := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    have hR : (U ⊗ₖ (1 : QMat))ᴴ * ((1 : QMat) ⊗ₖ V2) = ((1 : QMat) ⊗ₖ V2) * (U ⊗ₖ (1 : QMat))ᴴ := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    calc ((1 : QMat) ⊗ₖ V2)ᴴ * ((U ⊗ₖ (1 : QMat)) * M * (U ⊗ₖ (1 : QMat))ᴴ) * ((1 : QMat) ⊗ₖ V2)
        = (((1 : QMat) ⊗ₖ V2)ᴴ * (U ⊗ₖ (1 : QMat))) * M * ((U ⊗ₖ (1 : QMat))ᴴ * ((1 : QMat) ⊗ₖ V2)) := by
          simp only [Matrix.mul_assoc]
      _ = (U ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ V2)ᴴ * M * (((1 : QMat) ⊗ₖ V2) * (U ⊗ₖ (1 : QMat))ᴴ) := by
          rw [hL, hR]
      _ = (U ⊗ₖ (1 : QMat)) * (((1 : QMat) ⊗ₖ V2)ᴴ * M * ((1 : QMat) ⊗ₖ V2)) * (U ⊗ₖ (1 : QMat))ᴴ := by
          simp only [Matrix.mul_assoc]
  rw [hComm]
  let N := ((1 : QMat) ⊗ₖ V2)ᴴ * M * ((1 : QMat) ⊗ₖ V2)
  change ((U ⊗ₖ (1 : QMat)) * N * (U ⊗ₖ (1 : QMat))ᴴ) (a1, b) (a2, b) = 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hyb : y = b
  · subst y
    have hIn : (∑ p1 : Qubit, ∑ p2 : Qubit,
        (U a1 p1 * if b = p2 then (1 : ℂ) else 0) * N (p1, p2) (x, b)) = 0 := by
      refine Finset.sum_eq_zero fun p1 _ => ?_
      rw [Finset.sum_eq_single b]
      · dsimp only [N]; rw [hV2 b p1 x, mul_zero]
      · intro p2 _ hp2; simp [Ne.symm hp2]
      · simp
    rw [hIn, zero_mul]
  · simp [Ne.symm hyb]

/-- **Decoupled `OffA + OffB` `DiagZero` → `False` Theorem:**
Every legal word `w` admitting a decoupled per-site monomial gauge `(RA, RB, UA, VB)` forces every
`compressedEffect ctx.ω.matrix ctx.T k` to be strictly diagonal, contradicting `hKern` + `H ≠ 0`!
Immediately closes ALL `C-H` words, ALL pure-`siteA` + `siteB`-local words, ALL pure-`siteB` +
`siteA`-local words, and every consistent monomial-gauge word! -/
theorem b2r3_3b3_decoupled_gauge_false [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hTerm : ctx.T = localCircuit w)
    (hDec : IsDecoupledMonomialGauge w) :
    False := by
  obtain ⟨RA, RB, UA, VB, hFrame, hGA, hGB⟩ := hDec
  let InDec (k : Bus B) (M : PMat) : Prop :=
    ∃ MA MB : PMat, M = MA + MB ∧
      (if k ∈ RA then IsOffA (UA k) MA else MA = 0) ∧
      (if k ∈ RB then IsOffB (VB k) MB else MB = 0)
  have hRowCases : ∀ (g : SiteGate B), g * gᴴ = 1 → ∀ (S : Set (Bus B)), IsR3SplitOrLocal g S →
      ∀ m : Bus B,
      (∃ (x : Bus B) (U : QMat), x ∉ S ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        (∀ c k a, g (c, k) (a, x) = if k = m then U c a else 0) ∧
        (∀ c a y, y ≠ x → g (c, m) (a, y) = 0)) ∨
      (∃ (u j m0 m1 : Bus B) (c : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
        u ∈ S ∧ j ≠ u ∧ m0 ≠ m1 ∧ (m = m0 ∨ m = m1) ∧
        φ0 * star φ0 = 1 ∧ φ1 * star φ1 = 1 ∧ ψ0 * star ψ0 = 1 ∧ ψ1 * star ψ1 = 1 ∧
        (∀ b k, g (b, k) (0, u) = if b = c ∧ k = m0 then φ0 else 0) ∧
        (∀ b k, g (b, k) (1, u) = if b = c ∧ k = m1 then φ1 else 0) ∧
        (∀ b k, g (b, k) (0, j) = if b = 1 - c ∧ k = m0 then ψ0 else 0) ∧
        (∀ b k, g (b, k) (1, j) = if b = 1 - c ∧ k = m1 then ψ1 else 0) ∧
        (∀ b a y, y ≠ u → y ≠ j → g (b, m) (a, y) = 0)) := by
    intro g hgr S hS m
    have hRowNz : ∃ a₀ : Qubit, ∃ x₀ : Bus B, g (0, m) (a₀, x₀) ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h1 := congrFun (congrFun hgr (0, m)) (0, m)
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
    obtain ⟨a₀, x₀, hx₀⟩ := hRowNz
    by_cases hMemS : x₀ ∈ S
    · obtain ⟨j, c, m0, m1, φ0, φ1, ψ0, ψ1, hju, _, hm01, hφ0, hφ1, hψ0, hψ1, _,
        hU0, hU1, hJ0, hJ1⟩ := hS.2 x₀ hMemS
      have hmEq : m = m0 ∨ m = m1 := by
        rcases qubit_cases a₀ with rfl | rfl
        · by_contra hNot; push_neg at hNot; exact hx₀ (by simp [hU0, hNot.1])
        · by_contra hNot; push_neg at hNot; exact hx₀ (by simp [hU1, hNot.2])
      have hRowZ : ∀ b a y, y ≠ x₀ → y ≠ j → g (b, m) (a, y) = 0 := by
        intro b a y hyx hyj
        have hUnitHit : ∃ z₀ : Qubit × Bus B, (z₀.2 = x₀ ∨ z₀.2 = j) ∧
            g (b, m) z₀ * star (g (b, m) z₀) = 1 := by
          rcases hmEq with rfl | rfl
          · rcases qubit_eq_or_one_sub c b with rfl | rfl
            · exact ⟨(0, x₀), Or.inl rfl, by rw [hU0, if_pos ⟨rfl, rfl⟩]; exact hφ0⟩
            · exact ⟨(0, j), Or.inr rfl, by rw [hJ0, if_pos ⟨rfl, rfl⟩]; exact hψ0⟩
          · rcases qubit_eq_or_one_sub c b with rfl | rfl
            · exact ⟨(1, x₀), Or.inl rfl, by rw [hU1, if_pos ⟨rfl, rfl⟩]; exact hφ1⟩
            · exact ⟨(1, j), Or.inr rfl, by rw [hJ1, if_pos ⟨rfl, rfl⟩]; exact hψ1⟩
        obtain ⟨z₀, hz₀, hNorm1⟩ := hUnitHit
        have hRowNorm : ∑ w : Qubit × Bus B, g (b, m) w * star (g (b, m) w) = 1 := by
          have h := congrFun (congrFun hgr (b, m)) (b, m)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hNorm1] at hRowNorm
        have hRest0 : ∑ w ∈ Finset.univ.erase z₀, (g (b, m) w * star (g (b, m) w)).re = 0 := by
          have h1 : ∑ w ∈ Finset.univ.erase z₀, g (b, m) w * star (g (b, m) w) = 0 :=
            add_left_cancel (hRowNorm.trans (add_zero 1).symm)
          simpa using congrArg Complex.re h1
        have hnn : ∀ w ∈ Finset.univ.erase z₀, 0 ≤ (g (b, m) w * star (g (b, m) w)).re := fun w _ => by
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
            sub_neg_eq_add]; nlinarith
        have hne : (a, y) ≠ z₀ := fun he => by
          have h2 : y = z₀.2 := congrArg Prod.snd he
          rcases hz₀ with h | h
          · exact hyx (h2.trans h)
          · exact hyj (h2.trans h)
        have hTerm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hRest0 (a, y)
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add] at hTerm
        exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
      exact Or.inr ⟨x₀, j, m0, m1, c, φ0, φ1, ψ0, ψ1, hMemS, hju, hm01, hmEq,
        hφ0, hφ1, hψ0, hψ1, hU0, hU1, hJ0, hJ1, hRowZ⟩
    · obtain ⟨mu, U, hUl, hUr, hCol⟩ := hS.1 x₀ hMemS
      have hmu : mu = m := by
        by_contra hne; exact hx₀ (by rw [hCol 0 m a₀, if_neg (Ne.symm hne)])
      subst mu
      have hRowZ : ∀ c a y, y ≠ x₀ → g (c, m) (a, y) = 0 := by
        intro c a y hyx
        have hRowNorm : ∑ z : Qubit × Bus B, g (c, m) z * star (g (c, m) z) = 1 := by
          have h := congrFun (congrFun hgr (c, m)) (c, m)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hXNorm : ∑ a' : Qubit, g (c, m) (a', x₀) * star (g (c, m) (a', x₀)) = 1 := by
          have h := congrFun (congrFun hUr c) c
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hCol] using h
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hXNorm] at hRowNorm
        have hRest : ∑ y' ∈ Finset.univ.erase x₀, ∑ a' : Qubit,
            (g (c, m) (a', y') * star (g (c, m) (a', y'))).re = 0 := by
          have h1 : ∑ y' ∈ Finset.univ.erase x₀, ∑ a' : Qubit,
              g (c, m) (a', y') * star (g (c, m) (a', y')) = 0 :=
            add_left_cancel (hRowNorm.trans (add_zero 1).symm)
          simpa using congrArg Complex.re h1
        have hnn1 : ∀ y' ∈ Finset.univ.erase x₀,
            0 ≤ ∑ a' : Qubit, (g (c, m) (a', y') * star (g (c, m) (a', y'))).re := fun y' _ =>
          Finset.sum_nonneg fun a' _ => by
            simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
              sub_neg_eq_add]; nlinarith
        have hY := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hRest y
          (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩)
        have hnn2 : ∀ a' ∈ (Finset.univ : Finset Qubit),
            0 ≤ (g (c, m) (a', y) * star (g (c, m) (a', y))).re := fun a' _ => by
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
            sub_neg_eq_add]; nlinarith
        have hA := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hY a (Finset.mem_univ a)
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add] at hA
        exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
      exact Or.inl ⟨x₀, U, hMemS, hUl, hUr, hCol, hRowZ⟩
  -- Helper: any matrix whose Alice-diagonal blocks (a, b1), (a, b2) vanish is IsOffA U when IsZNorm2 U!
  have hIsOffA_of_std : ∀ (U : QMat) (M : PMat), IsZNorm2 U →
      (∀ a b1 b2 : Qubit, M (a, b1) (a, b2) = 0) → IsOffA U M := by
    intro U M hU h0
    have h1 : IsOffA (1 : QMat) M := by
      intro a b1 b2
      simpa [Matrix.one_kronecker_one] using h0 a b1 b2
    have h2 := isOffA_conj_monomial (1 : QMat) U M h1 hU
    simpa using h2
  have hIsOffB_of_std : ∀ (V : QMat) (M : PMat), IsZNorm2 V →
      (∀ b a1 a2 : Qubit, M (a1, b) (a2, b) = 0) → IsOffB V M := by
    intro V M hV h0
    have h1 : IsOffB (1 : QMat) M := by
      intro b a1 a2
      simpa [Matrix.one_kronecker_one] using h0 b a1 a2
    have h2 := isOffB_conj_monomial (1 : QMat) V M h1 hV
    simpa using h2
  -- Helper: IsOffA U M with IsZNorm2 U implies M (a, b1) (a, b2) = 0!
  have hStd_of_isOffA : ∀ (U : QMat) (M : PMat), Uᴴ * U = 1 → IsZNorm2 U → IsOffA U M →
      ∀ a b1 b2 : Qubit, M (a, b1) (a, b2) = 0 := by
    intro U M hUl hU hM a b1 b2
    have hUh : IsZNorm2 Uᴴ := by
      rcases hU with ⟨h00, h11⟩ | ⟨h01, h10⟩
      · exact Or.inl ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩
      · exact Or.inr ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩
    have h1 := isOffA_conj_monomial U Uᴴ M hM hUh
    rw [mul_eq_one_comm.mp hUl] at h1
    simpa [Matrix.one_kronecker_one] using h1 a b1 b2
  have hStd_of_isOffB : ∀ (V : QMat) (M : PMat), Vᴴ * V = 1 → IsZNorm2 V → IsOffB V M →
      ∀ b a1 a2 : Qubit, M (a1, b) (a2, b) = 0 := by
    intro V M hVl hV hM b a1 a2
    have hVh : IsZNorm2 Vᴴ := by
      rcases hV with ⟨h00, h11⟩ | ⟨h01, h10⟩
      · exact Or.inl ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩
      · exact Or.inr ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩
    have h1 := isOffB_conj_monomial V Vᴴ M hM hVh
    rw [mul_eq_one_comm.mp hVl] at h1
    simpa [Matrix.one_kronecker_one] using h1 b a1 a2
  -- Helper: Alice-diagonal block selector preserves IsOffB!
  have hSelectA_isOffB : ∀ (V : QMat) (c0 a0 : Qubit) (φ : ℂ) (M : PMat), IsOffB V M →
      IsOffB V (Matrix.of fun p q : Path =>
        if p.1 = c0 ∧ q.1 = c0 then (φ * star φ) * M (a0, p.2) (a0, q.2) else 0) := by
    intro V c0 a0 φ M hM b a1 a2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · simp only [↓reduceIte, one_mul]
      have hIn (y : Qubit) :
          (∑ p1 : Qubit, ∑ p2 : Qubit,
            star ((if p1 = a1 then (1 : ℂ) else 0) * V p2 b) *
              if p1 = c0 ∧ a2 = c0 then φ * star φ * M (a0, p2) (a0, y) else 0) =
          if a1 = c0 ∧ a2 = c0 then
            (φ * star φ) * ∑ p2 : Qubit, star (V p2 b) * M (a0, p2) (a0, y)
          else 0 := by
        rw [Finset.sum_eq_single a1]
        · by_cases hcc : a1 = c0 ∧ a2 = c0
          · rw [if_pos hcc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p2 _ => by simp [hcc]; ring
          · rw [if_neg hcc]
            refine Finset.sum_eq_zero fun p2 _ => by simp [hcc]
        · intro p1 _ hp1; refine Finset.sum_eq_zero fun p2 _ => by simp [hp1]
        · simp
      simp_rw [hIn]
      by_cases hcc : a1 = c0 ∧ a2 = c0
      · simp only [if_pos hcc]
        have hEq : (∑ y : Qubit, (φ * star φ * ∑ p2 : Qubit, star (V p2 b) * M (a0, p2) (a0, y)) * V y b) =
            (φ * star φ) * (((1 : QMat) ⊗ₖ V)ᴴ * M * ((1 : QMat) ⊗ₖ V)) (a0, b) (a0, b) := by
          symm
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a0]
          · simp only [↓reduceIte, one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single a0]
            · simp only [↓reduceIte, one_mul, Fin.sum_univ_two]; ring
            · intro p1 _ hp1; refine Finset.sum_eq_zero fun p2 _ => by simp [hp1]
            · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
          · simp
        rw [hEq, hM b a0 a0, mul_zero]
      · simp [hcc]
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
    · simp
  have hSelectB_isOffA : ∀ (U : QMat) (c0 b0 : Qubit) (φ : ℂ) (M : PMat), IsOffA U M →
      IsOffA U (Matrix.of fun p q : Path =>
        if p.2 = c0 ∧ q.2 = c0 then (φ * star φ) * M (p.1, b0) (q.1, b0) else 0) := by
    intro U c0 b0 φ M hM a b1 b2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single b2]
    · simp only [↓reduceIte, mul_one]
      have hIn (x : Qubit) :
          (∑ p1 : Qubit, ∑ p2 : Qubit,
            star (U p1 a * if p2 = b1 then (1 : ℂ) else 0) *
              if p2 = c0 ∧ b2 = c0 then φ * star φ * M (p1, b0) (x, b0) else 0) =
          if b1 = c0 ∧ b2 = c0 then
            (φ * star φ) * ∑ p1 : Qubit, star (U p1 a) * M (p1, b0) (x, b0)
          else 0 := by
        by_cases hcc : b1 = c0 ∧ b2 = c0
        · rw [if_pos hcc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [Finset.sum_eq_single b1]
          · simp [hcc]; ring
          · intro p2 _ hp2; simp [hp2]
          · simp
        · rw [if_neg hcc]
          refine Finset.sum_eq_zero fun p1 _ => ?_
          rw [Finset.sum_eq_single b1]
          · simp [hcc]
          · intro p2 _ hp2; simp [hp2]
          · simp
      simp_rw [hIn]
      by_cases hcc : b1 = c0 ∧ b2 = c0
      · simp only [if_pos hcc]
        have hEq : (∑ x : Qubit, (φ * star φ * ∑ p1 : Qubit, star (U p1 a) * M (p1, b0) (x, b0)) * U x a) =
            (φ * star φ) * ((U ⊗ₖ (1 : QMat))ᴴ * M * (U ⊗ₖ (1 : QMat))) (a, b0) (a, b0) := by
          symm
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Fintype.sum_prod_type]
          rw [Finset.sum_comm, Finset.sum_eq_single b0]
          · simp only [↓reduceIte, mul_one, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hI2 : (∑ p1 : Qubit, ∑ p2 : Qubit,
                star (U p1 a * if p2 = b0 then (1 : ℂ) else 0) * M (p1, p2) (x, b0)) =
                ∑ p1 : Qubit, star (U p1 a) * M (p1, b0) (x, b0) := by
              refine Finset.sum_congr rfl fun p1 _ => ?_
              rw [Finset.sum_eq_single b0]
              · simp
              · intro p2 _ hp2; simp [hp2]
              · simp
            rw [hI2]; simp only [Fin.sum_univ_two]; ring
          · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
          · simp
        rw [hEq, hM a b0 b0, mul_zero]
      · simp [hcc]
    · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
    · simp
  -- Inductive proof over prefixes p of w!
  have hInd : ∀ (p : List (LocalLetter B)), (∀ l ∈ p, l ∈ w) →
      ∀ k a b : Bus B, a ≠ b → InDec k (matterBlock ctx.ω.matrix (localCircuit p) k b a) := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro _ k a b hab
      have h0 : matterBlock ctx.ω.matrix (localCircuit ([] : List (LocalLetter B))) k b a = 0 := by
        ext r s
        simp only [localCircuit, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
          columnBlock, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hka : k = a
        · subst hka
          have hL0 : ∑ y : Path, (if (r, k) = (y, b) then (1 : ℂ) else 0) * ctx.ω.matrix y x = 0 :=
            Finset.sum_eq_zero fun y _ => by
              have hne : (r, k) ≠ (y, b) := fun h => hab (congrArg Prod.snd h)
              simp [hne]
          rw [hL0, zero_mul]
        · simp [hka]
      rw [h0]
      refine ⟨0, 0, by simp, ?_, ?_⟩
      · split_ifs
        · intro _ _ _; simp
        · rfl
      · split_ifs
        · intro _ _ _; simp
        · rfl
    | append_singleton p ℓ ih =>
      intro hSub k a b hab
      have hIH := ih fun l hl => hSub l (List.mem_append_left [ℓ] hl)
      have hℓw : ℓ ∈ w := hSub ℓ (List.mem_append_right p (List.mem_singleton_self ℓ))
      have hℓG : ℓ.toMatrix ∈ ctx.G := hMem ℓ hℓw
      have hSing : localCircuit [ℓ] = ℓ.toMatrix := by simp [localCircuit]
      rw [localCircuit_append, hSing]
      cases ℓ with
      | siteA g =>
        simp only [LocalLetter.toMatrix]
        obtain ⟨S, hS, hLoc, hSplit⟩ := hGA g hℓw
        have hgr : g * gᴴ = 1 :=
          mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hℓG).1)
        rcases hRowCases g hgr S hS k with
          ⟨x, U, hx, _hUl, _hUr, hCol, hRowZ⟩ |
          ⟨u, j, m0, m1, c, φ0, φ1, ψ0, ψ1, huS, hju, hm01, hmEq, hφ0, hφ1, hψ0, hψ1,
            hU0, hU1, hJ0, hJ1, hRowZ⟩
        · -- Local siteA step: matterBlock(gW, k) = (U ⊗ 1) * matterBlock(W, x) * (U ⊗ 1)ᴴ
          have hStep : matterBlock ctx.ω.matrix (localLiftA g * localCircuit p) k b a =
              (U ⊗ₖ (1 : QMat)) * matterBlock ctx.ω.matrix (localCircuit p) x b a *
                (U ⊗ₖ (1 : QMat))ᴴ := by
            have hCB : ∀ y : Bus B, columnBlock (localLiftA g * localCircuit p) k y =
                (U ⊗ₖ (1 : QMat)) * columnBlock (localCircuit p) x y := by
              intro y; ext ⟨a1, b1⟩ q
              simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
              rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                Finset.sum_eq_single x]
              · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
                  Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
                  Matrix.one_apply]
                refine Finset.sum_congr rfl fun a2 _ => ?_
                rw [Finset.sum_eq_single b1]
                · simp [hCol a1 k a2]
                · intro b2 _ hb2; simp [Ne.symm hb2]
                · simp
              · intro z _ hzx
                rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b2 _ => ?_
                simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hRowZ a1 a2 z hzx]
              · simp
            simp only [matterBlock, hCB b, hCB a, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hStep]
          obtain ⟨MA, MB, hEq, hA, hB⟩ := hIH x a b hab
          have hL := hLoc x hx k U hCol
          refine ⟨(U ⊗ₖ (1 : QMat)) * MA * (U ⊗ₖ (1 : QMat))ᴴ,
                  (U ⊗ₖ (1 : QMat)) * MB * (U ⊗ₖ (1 : QMat))ᴴ,
                  by rw [hEq, Matrix.mul_add, Matrix.add_mul], ?_, ?_⟩
          · by_cases hxA : x ∈ RA
            · rw [if_pos hxA] at hA
              obtain ⟨hkA, hZA⟩ := hL.1 hxA
              rw [if_pos hkA]
              exact isOffA_conj_localA U (UA x) (UA k) MA hA (hFrame x).1 hZA
            · rw [if_neg hxA] at hA; rw [hA]; simp only [Matrix.mul_zero, Matrix.zero_mul]
              split_ifs
              · intro _ _ _; simp
          · by_cases hxB : x ∈ RB
            · rw [if_pos hxB] at hB
              obtain ⟨hkB, hZB⟩ := hL.2 hxB
              rw [if_pos hkB]
              exact isOffB_conj_localA_any (VB x) (VB k) U MB hB (hFrame x).2.2.1 hZB
            · rw [if_neg hxB] at hB; rw [hB]; simp only [Matrix.mul_zero, Matrix.zero_mul]
              split_ifs
              · intro _ _ _; simp
        · -- Split siteA step at k ∈ {m0, m1}:
          have hSp := hSplit u huS j c m0 m1 φ0 φ1 ψ0 ψ1 hU0 hU1 hJ0 hJ1
          let M : PMat := matterBlock ctx.ω.matrix (localLiftA g * localCircuit p) k b a
          let Mu : PMat := matterBlock ctx.ω.matrix (localCircuit p) u b a
          let Mj : PMat := matterBlock ctx.ω.matrix (localCircuit p) j b a
          -- Pick a0, φu, ψj depending on k = m0 vs k = m1
          have hData : ∃ (a0 : Qubit) (φu ψj : ℂ),
              k ∈ RA ∧ IsZNorm2 (UA k) ∧
              (u ∈ RB → k ∈ RB ∧ IsZNorm2 ((VB k)ᴴ * VB u)) ∧
              (j ∈ RB → k ∈ RB ∧ IsZNorm2 ((VB k)ᴴ * VB j)) ∧
              (∀ b1 b2 : Qubit,
                M (c, b1) (c, b2) = (φu * star φu) * Mu (a0, b1) (a0, b2) ∧
                M (1 - c, b1) (1 - c, b2) = (ψj * star ψj) * Mj (a0, b1) (a0, b2)) := by
            rcases hmEq with rfl | rfl
            · refine ⟨0, φ0, ψ0, hSp.1, hSp.2.2.1,
                fun hu => ⟨(hSp.2.2.2.2.2.2.1 hu).1, (hSp.2.2.2.2.2.2.1 hu).2.2.1⟩,
                fun hj => ⟨(hSp.2.2.2.2.2.2.2 hj).1, (hSp.2.2.2.2.2.2.2 hj).2.2.1⟩, ?_⟩
              intro b1 b2
              have hCB_c (b' : Qubit) (y : Bus B) (q : Path) :
                  columnBlock (localLiftA g * localCircuit p) k y (c, b') q =
                    φ0 * columnBlock (localCircuit p) u y (0, b') q := by
                simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
                rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                  Finset.sum_eq_single u]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single 0]
                  · rw [Finset.sum_eq_single b']
                    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hU0]
                    · intro b'' _ hb''; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hb'']
                    · simp
                  · intro a' _ ha'
                    refine Finset.sum_eq_zero fun b'' _ => by
                      rcases qubit_cases a' with rfl | rfl
                      · exact (ha' rfl).elim
                      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hU1, hm01]
                  · simp
                · intro z _ hzu
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                  refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b'' _ => ?_
                  by_cases hzj : z = j
                  · subst hzj
                    rcases qubit_cases a' with rfl | rfl <;>
                      simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ0, hJ1, qubit_ne_one_sub c]
                  · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hRowZ c a' z hzu hzj]
                · simp
              have hCB_1c (b' : Qubit) (y : Bus B) (q : Path) :
                  columnBlock (localLiftA g * localCircuit p) k y (1 - c, b') q =
                    ψ0 * columnBlock (localCircuit p) j y (0, b') q := by
                simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
                rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                  Finset.sum_eq_single j]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single 0]
                  · rw [Finset.sum_eq_single b']
                    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ0]
                    · intro b'' _ hb''; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hb'']
                    · simp
                  · intro a' _ ha'
                    refine Finset.sum_eq_zero fun b'' _ => by
                      rcases qubit_cases a' with rfl | rfl
                      · exact (ha' rfl).elim
                      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ1, hm01]
                  · simp
                · intro z _ hzj
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                  refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b'' _ => ?_
                  by_cases hzu : z = u
                  · subst hzu
                    rcases qubit_cases a' with rfl | rfl <;>
                      simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hU0, hU1, (qubit_ne_one_sub c).symm]
                  · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hRowZ (1 - c) a' z hzu hzj]
                · simp
              constructor
              · simp only [M, Mu, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  hCB_c b1 b, hCB_c b2 a, star_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hL : (∑ y : Path, φ0 * columnBlock (localCircuit p) u b (0, b1) y * ctx.ω.matrix y x) =
                    φ0 * ∑ y : Path, columnBlock (localCircuit p) u b (0, b1) y * ctx.ω.matrix y x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hL]; ring
              · simp only [M, Mj, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  hCB_1c b1 b, hCB_1c b2 a, star_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hL : (∑ y : Path, ψ0 * columnBlock (localCircuit p) j b (0, b1) y * ctx.ω.matrix y x) =
                    ψ0 * ∑ y : Path, columnBlock (localCircuit p) j b (0, b1) y * ctx.ω.matrix y x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hL]; ring
            · refine ⟨1, φ1, ψ1, hSp.2.1, hSp.2.2.2.1,
                fun hu => ⟨(hSp.2.2.2.2.2.2.1 hu).2.1, (hSp.2.2.2.2.2.2.1 hu).2.2.2⟩,
                fun hj => ⟨(hSp.2.2.2.2.2.2.2 hj).2.1, (hSp.2.2.2.2.2.2.2 hj).2.2.2⟩, ?_⟩
              intro b1 b2
              have hCB_c (b' : Qubit) (y : Bus B) (q : Path) :
                  columnBlock (localLiftA g * localCircuit p) k y (c, b') q =
                    φ1 * columnBlock (localCircuit p) u y (1, b') q := by
                simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
                rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                  Finset.sum_eq_single u]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single 1]
                  · rw [Finset.sum_eq_single b']
                    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hU1]
                    · intro b'' _ hb''; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hb'']
                    · simp
                  · intro a' _ ha'
                    refine Finset.sum_eq_zero fun b'' _ => by
                      rcases qubit_cases a' with rfl | rfl
                      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hU0, hm01.symm]
                      · exact (ha' rfl).elim
                  · simp
                · intro z _ hzu
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                  refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b'' _ => ?_
                  by_cases hzj : z = j
                  · subst hzj
                    rcases qubit_cases a' with rfl | rfl <;>
                      simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ0, hJ1, qubit_ne_one_sub c]
                  · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hRowZ c a' z hzu hzj]
                · simp
              have hCB_1c (b' : Qubit) (y : Bus B) (q : Path) :
                  columnBlock (localLiftA g * localCircuit p) k y (1 - c, b') q =
                    ψ1 * columnBlock (localCircuit p) j y (1, b') q := by
                simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
                rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                  Finset.sum_eq_single j]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single 1]
                  · rw [Finset.sum_eq_single b']
                    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ1]
                    · intro b'' _ hb''; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hb'']
                    · simp
                  · intro a' _ ha'
                    refine Finset.sum_eq_zero fun b'' _ => by
                      rcases qubit_cases a' with rfl | rfl
                      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ0, hm01.symm]
                      · exact (ha' rfl).elim
                  · simp
                · intro z _ hzj
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                  refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b'' _ => ?_
                  by_cases hzu : z = u
                  · subst hzu
                    rcases qubit_cases a' with rfl | rfl <;>
                      simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hU0, hU1, (qubit_ne_one_sub c).symm]
                  · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hRowZ (1 - c) a' z hzu hzj]
                · simp
              constructor
              · simp only [M, Mu, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  hCB_c b1 b, hCB_c b2 a, star_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hL : (∑ y : Path, φ1 * columnBlock (localCircuit p) u b (1, b1) y * ctx.ω.matrix y x) =
                    φ1 * ∑ y : Path, columnBlock (localCircuit p) u b (1, b1) y * ctx.ω.matrix y x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hL]; ring
              · simp only [M, Mj, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  hCB_1c b1 b, hCB_1c b2 a, star_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hL : (∑ y : Path, ψ1 * columnBlock (localCircuit p) j b (1, b1) y * ctx.ω.matrix y x) =
                    ψ1 * ∑ y : Path, columnBlock (localCircuit p) j b (1, b1) y * ctx.ω.matrix y x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hL]; ring
          obtain ⟨a0, φu, ψj, hkRA, hUAk, hRB_u, hRB_j, hDiagBlocks⟩ := hData
          obtain ⟨MAu, MBu, hEqU, hAu, hBu⟩ := hIH u a b hab
          obtain ⟨MAj, MBj, hEqJ, hAj, hBj⟩ := hIH j a b hab
          -- Since UA u and UA j are monomial (or MA=0), MAu(a0,b1)(a0,b2) = 0 and MAj(a0,b1)(a0,b2) = 0!
          have hMAu0 : ∀ b1 b2, MAu (a0, b1) (a0, b2) = 0 := by
            by_cases huA : u ∈ RA
            · rw [if_pos huA] at hAu
              exact hStd_of_isOffA (UA u) MAu (hFrame u).1 (hSp.2.2.2.2.1 huA) hAu a0
            · rw [if_neg huA] at hAu; rw [hAu]; simp
          have hMAj0 : ∀ b1 b2, MAj (a0, b1) (a0, b2) = 0 := by
            by_cases hjA : j ∈ RA
            · rw [if_pos hjA] at hAj
              exact hStd_of_isOffA (UA j) MAj (hFrame j).1 (hSp.2.2.2.2.2.1 hjA) hAj a0
            · rw [if_neg hjA] at hAj; rw [hAj]; simp
          -- Split M = M_offA + M_diagA, where M_diagA comes purely from MBu and MBj!
          let M_offA : PMat := Matrix.of fun p q => if p.1 ≠ q.1 then M p q else 0
          let M_dU : PMat := Matrix.of fun p q =>
            if p.1 = c ∧ q.1 = c then (φu * star φu) * MBu (a0, p.2) (a0, q.2) else 0
          let M_dJ : PMat := Matrix.of fun p q =>
            if p.1 = 1 - c ∧ q.1 = 1 - c then (ψj * star ψj) * MBj (a0, p.2) (a0, q.2) else 0
          refine ⟨M_offA, M_dU + M_dJ, ?_, ?_, ?_⟩
          · ext ⟨a1, b1⟩ ⟨a2, b2⟩
            change M (a1, b1) (a2, b2) = (M_offA + (M_dU + M_dJ)) (a1, b1) (a2, b2)
            simp only [Matrix.add_apply, M_offA, M_dU, M_dJ, Matrix.of_apply]
            by_cases ha : a1 = a2
            · subst ha
              rw [if_neg (not_not.mpr rfl), zero_add]
              rcases qubit_eq_or_one_sub c a1 with ha1 | ha1
              · rw [ha1, if_pos ⟨rfl, rfl⟩, if_neg (fun h => qubit_ne_one_sub c h.1), add_zero]
                rw [(hDiagBlocks b1 b2).1]; dsimp only [Mu]
                rw [hEqU, Matrix.add_apply, hMAu0 b1 b2, zero_add]
              · rw [ha1, if_neg (fun h => (qubit_ne_one_sub c).symm h.1), if_pos ⟨rfl, rfl⟩, zero_add]
                rw [(hDiagBlocks b1 b2).2]; dsimp only [Mj]
                rw [hEqJ, Matrix.add_apply, hMAj0 b1 b2, zero_add]
            · rw [if_pos ha]
              have h1 : ¬ (a1 = c ∧ a2 = c) := fun h => ha (h.1.trans h.2.symm)
              have h2 : ¬ (a1 = 1 - c ∧ a2 = 1 - c) := fun h => ha (h.1.trans h.2.symm)
              simp [h1, h2]
          · rw [if_pos hkRA]
            exact hIsOffA_of_std (UA k) M_offA hUAk fun a' b1 b2 => by simp [M_offA]
          · by_cases hkRB : k ∈ RB
            · rw [if_pos hkRB]
              have hMdU : IsOffB (VB k) M_dU := by
                by_cases huB : u ∈ RB
                · rw [if_pos huB] at hBu
                  have hBuK : IsOffB (VB k) MBu := by
                    have h1 := isOffB_conj_localA_any (VB u) (VB k) (1 : QMat) MBu hBu
                      (hFrame u).2.2.1 (hRB_u huB).2
                    simpa [Matrix.one_kronecker_one] using h1
                  exact hSelectA_isOffB (VB k) c a0 φu MBu hBuK
                · rw [if_neg huB] at hBu
                  have hZ : M_dU = 0 := by ext p q; simp [M_dU, hBu]
                  rw [hZ]; intro _ _ _; simp
              have hMdJ : IsOffB (VB k) M_dJ := by
                by_cases hjB : j ∈ RB
                · rw [if_pos hjB] at hBj
                  have hBjK : IsOffB (VB k) MBj := by
                    have h1 := isOffB_conj_localA_any (VB j) (VB k) (1 : QMat) MBj hBj
                      (hFrame j).2.2.1 (hRB_j hjB).2
                    simpa [Matrix.one_kronecker_one] using h1
                  exact hSelectA_isOffB (VB k) (1 - c) a0 ψj MBj hBjK
                · rw [if_neg hjB] at hBj
                  have hZ : M_dJ = 0 := by ext p q; simp [M_dJ, hBj]
                  rw [hZ]; intro _ _ _; simp
              intro b' a1 a2
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hMdU b' a1 a2, hMdJ b' a1 a2, add_zero]
            · rw [if_neg hkRB]
              have huNot : u ∉ RB := fun hu => hkRB (hRB_u hu).1
              have hjNot : j ∉ RB := fun hj => hkRB (hRB_j hj).1
              rw [if_neg huNot] at hBu; rw [if_neg hjNot] at hBj
              ext p q; simp [M_dU, M_dJ, hBu, hBj]
      | siteB h =>
        simp only [LocalLetter.toMatrix]
        obtain ⟨S, hS, hLoc, hSplit⟩ := hGB h hℓw
        have hhr : h * hᴴ = 1 :=
          mul_eq_one_comm.mp (localLiftB_unitary_left h (ctx.hG_unit _ hℓG).1)
        rcases hRowCases h hhr S hS k with
          ⟨x, V, hx, _hVl, _hVr, hCol, hRowZ⟩ |
          ⟨u, j, m0, m1, c, φ0, φ1, ψ0, ψ1, huS, hju, hm01, hmEq, hφ0, hφ1, hψ0, hψ1,
            hU0, hU1, hJ0, hJ1, hRowZ⟩
        · -- Local siteB step
          have hStep : matterBlock ctx.ω.matrix (localLiftB h * localCircuit p) k b a =
              ((1 : QMat) ⊗ₖ V) * matterBlock ctx.ω.matrix (localCircuit p) x b a *
                ((1 : QMat) ⊗ₖ V)ᴴ := by
            have hCB : ∀ y : Bus B, columnBlock (localLiftB h * localCircuit p) k y =
                ((1 : QMat) ⊗ₖ V) * columnBlock (localCircuit p) x y := by
              intro y; ext ⟨a1, b1⟩ q
              simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
              rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                Finset.sum_eq_single x]
              · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
                  Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.kroneckerMap_apply,
                  Matrix.one_apply]
                rw [Finset.sum_eq_single a1]
                · symm
                  rw [Finset.sum_eq_single a1]
                  · refine Finset.sum_congr rfl fun b2 _ => by simp [hCol b1 k b2]
                  · intro a2 _ ha2; refine Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm ha2]
                  · simp
                · intro a2 _ ha2; refine Finset.sum_eq_zero fun b2 _ => by simp [Ne.symm ha2]
                · simp
              · intro z _ hzx
                rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b2 _ => ?_
                simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hRowZ b1 b2 z hzx]
              · simp
            simp only [matterBlock, hCB b, hCB a, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hStep]
          obtain ⟨MA, MB, hEq, hA, hB⟩ := hIH x a b hab
          have hL := hLoc x hx k V hCol
          refine ⟨((1 : QMat) ⊗ₖ V) * MA * ((1 : QMat) ⊗ₖ V)ᴴ,
                  ((1 : QMat) ⊗ₖ V) * MB * ((1 : QMat) ⊗ₖ V)ᴴ,
                  by rw [hEq, Matrix.mul_add, Matrix.add_mul], ?_, ?_⟩
          · by_cases hxA : x ∈ RA
            · rw [if_pos hxA] at hA
              obtain ⟨hkA, hZA⟩ := hL.2 hxA
              rw [if_pos hkA]
              exact isOffA_conj_localB_any (UA x) (UA k) V MA hA (hFrame x).1 hZA
            · rw [if_neg hxA] at hA; rw [hA]; simp only [Matrix.mul_zero, Matrix.zero_mul]
              split_ifs
              · intro _ _ _; simp
          · by_cases hxB : x ∈ RB
            · rw [if_pos hxB] at hB
              obtain ⟨hkB, hZB⟩ := hL.1 hxB
              rw [if_pos hkB]
              exact isOffB_conj_localB V (VB x) (VB k) MB hB (hFrame x).2.2.1 hZB
            · rw [if_neg hxB] at hB; rw [hB]; simp only [Matrix.mul_zero, Matrix.zero_mul]
              split_ifs
              · intro _ _ _; simp
        · -- Split siteB step at k ∈ {m0, m1}
          have hSp := hSplit u huS j c m0 m1 φ0 φ1 ψ0 ψ1 hU0 hU1 hJ0 hJ1
          let M : PMat := matterBlock ctx.ω.matrix (localLiftB h * localCircuit p) k b a
          let Mu : PMat := matterBlock ctx.ω.matrix (localCircuit p) u b a
          let Mj : PMat := matterBlock ctx.ω.matrix (localCircuit p) j b a
          have hData : ∃ (b0 : Qubit) (φu ψj : ℂ),
              k ∈ RB ∧ IsZNorm2 (VB k) ∧
              (u ∈ RA → k ∈ RA ∧ IsZNorm2 ((UA k)ᴴ * UA u)) ∧
              (j ∈ RA → k ∈ RA ∧ IsZNorm2 ((UA k)ᴴ * UA j)) ∧
              (∀ a1 a2 : Qubit,
                M (a1, c) (a2, c) = (φu * star φu) * Mu (a1, b0) (a2, b0) ∧
                M (a1, 1 - c) (a2, 1 - c) = (ψj * star ψj) * Mj (a1, b0) (a2, b0)) := by
            rcases hmEq with rfl | rfl
            · refine ⟨0, φ0, ψ0, hSp.1, hSp.2.2.1,
                fun hu => ⟨(hSp.2.2.2.2.2.2.1 hu).1, (hSp.2.2.2.2.2.2.1 hu).2.2.1⟩,
                fun hj => ⟨(hSp.2.2.2.2.2.2.2 hj).1, (hSp.2.2.2.2.2.2.2 hj).2.2.1⟩, ?_⟩
              intro a1 a2
              have hCB_c (a' : Qubit) (y : Bus B) (q : Path) :
                  columnBlock (localLiftB h * localCircuit p) k y (a', c) q =
                    φ0 * columnBlock (localCircuit p) u y (a', 0) q := by
                simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
                rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                  Finset.sum_eq_single u]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a']
                  · rw [Finset.sum_eq_single 0]
                    · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hU0]
                    · intro b' _ hb'
                      rcases qubit_cases b' with rfl | rfl
                      · exact (hb' rfl).elim
                      · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hU1, hm01]
                    · simp
                  · intro a'' _ ha''
                    refine Finset.sum_eq_zero fun b' _ => by
                      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Ne.symm ha'']
                  · simp
                · intro z _ hzu
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                  refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun b' _ => ?_
                  by_cases hzj : z = j
                  · subst hzj
                    rcases qubit_cases b' with rfl | rfl <;>
                      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hJ0, hJ1, qubit_ne_one_sub c]
                  · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hRowZ c b' z hzu hzj]
                · simp
              have hCB_1c (a' : Qubit) (y : Bus B) (q : Path) :
                  columnBlock (localLiftB h * localCircuit p) k y (a', 1 - c) q =
                    ψ0 * columnBlock (localCircuit p) j y (a', 0) q := by
                simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
                rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                  Finset.sum_eq_single j]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a']
                  · rw [Finset.sum_eq_single 0]
                    · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hJ0]
                    · intro b' _ hb'
                      rcases qubit_cases b' with rfl | rfl
                      · exact (hb' rfl).elim
                      · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hJ1, hm01]
                    · simp
                  · intro a'' _ ha''
                    refine Finset.sum_eq_zero fun b' _ => by
                      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Ne.symm ha'']
                  · simp
                · intro z _ hzj
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                  refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun b' _ => ?_
                  by_cases hzu : z = u
                  · subst hzu
                    rcases qubit_cases b' with rfl | rfl <;>
                      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hU0, hU1, (qubit_ne_one_sub c).symm]
                  · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hRowZ (1 - c) b' z hzu hzj]
                · simp
              constructor
              · simp only [M, Mu, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  hCB_c a1 b, hCB_c a2 a, star_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hL : (∑ y : Path, φ0 * columnBlock (localCircuit p) u b (a1, 0) y * ctx.ω.matrix y x) =
                    φ0 * ∑ y : Path, columnBlock (localCircuit p) u b (a1, 0) y * ctx.ω.matrix y x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hL]; ring
              · simp only [M, Mj, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  hCB_1c a1 b, hCB_1c a2 a, star_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hL : (∑ y : Path, ψ0 * columnBlock (localCircuit p) j b (a1, 0) y * ctx.ω.matrix y x) =
                    ψ0 * ∑ y : Path, columnBlock (localCircuit p) j b (a1, 0) y * ctx.ω.matrix y x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hL]; ring
            · refine ⟨1, φ1, ψ1, hSp.2.1, hSp.2.2.2.1,
                fun hu => ⟨(hSp.2.2.2.2.2.2.1 hu).2.1, (hSp.2.2.2.2.2.2.1 hu).2.2.2⟩,
                fun hj => ⟨(hSp.2.2.2.2.2.2.2 hj).2.1, (hSp.2.2.2.2.2.2.2 hj).2.2.2⟩, ?_⟩
              intro a1 a2
              have hCB_c (a' : Qubit) (y : Bus B) (q : Path) :
                  columnBlock (localLiftB h * localCircuit p) k y (a', c) q =
                    φ1 * columnBlock (localCircuit p) u y (a', 1) q := by
                simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
                rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                  Finset.sum_eq_single u]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a']
                  · rw [Finset.sum_eq_single 1]
                    · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hU1]
                    · intro b' _ hb'
                      rcases qubit_cases b' with rfl | rfl
                      · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hU0, hm01.symm]
                      · exact (hb' rfl).elim
                    · simp
                  · intro a'' _ ha''
                    refine Finset.sum_eq_zero fun b' _ => by
                      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Ne.symm ha'']
                  · simp
                · intro z _ hzu
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                  refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun b' _ => ?_
                  by_cases hzj : z = j
                  · subst hzj
                    rcases qubit_cases b' with rfl | rfl <;>
                      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hJ0, hJ1, qubit_ne_one_sub c]
                  · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hRowZ c b' z hzu hzj]
                · simp
              have hCB_1c (a' : Qubit) (y : Bus B) (q : Path) :
                  columnBlock (localLiftB h * localCircuit p) k y (a', 1 - c) q =
                    ψ1 * columnBlock (localCircuit p) j y (a', 1) q := by
                simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply]
                rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
                  Finset.sum_eq_single j]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a']
                  · rw [Finset.sum_eq_single 1]
                    · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hJ1]
                    · intro b' _ hb'
                      rcases qubit_cases b' with rfl | rfl
                      · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hJ0, hm01.symm]
                      · exact (hb' rfl).elim
                    · simp
                  · intro a'' _ ha''
                    refine Finset.sum_eq_zero fun b' _ => by
                      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Ne.symm ha'']
                  · simp
                · intro z _ hzj
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                  refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun b' _ => ?_
                  by_cases hzu : z = u
                  · subst hzu
                    rcases qubit_cases b' with rfl | rfl <;>
                      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hU0, hU1, (qubit_ne_one_sub c).symm]
                  · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hRowZ (1 - c) b' z hzu hzj]
                · simp
              constructor
              · simp only [M, Mu, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  hCB_c a1 b, hCB_c a2 a, star_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hL : (∑ y : Path, φ1 * columnBlock (localCircuit p) u b (a1, 1) y * ctx.ω.matrix y x) =
                    φ1 * ∑ y : Path, columnBlock (localCircuit p) u b (a1, 1) y * ctx.ω.matrix y x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hL]; ring
              · simp only [M, Mj, matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  hCB_1c a1 b, hCB_1c a2 a, star_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hL : (∑ y : Path, ψ1 * columnBlock (localCircuit p) j b (a1, 1) y * ctx.ω.matrix y x) =
                    ψ1 * ∑ y : Path, columnBlock (localCircuit p) j b (a1, 1) y * ctx.ω.matrix y x := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hL]; ring
          obtain ⟨b0, φu, ψj, hkRB, hVBk, hRA_u, hRA_j, hDiagBlocks⟩ := hData
          obtain ⟨MAu, MBu, hEqU, hAu, hBu⟩ := hIH u a b hab
          obtain ⟨MAj, MBj, hEqJ, hAj, hBj⟩ := hIH j a b hab
          have hMBu0 : ∀ a1 a2, MBu (a1, b0) (a2, b0) = 0 := by
            by_cases huB : u ∈ RB
            · rw [if_pos huB] at hBu
              exact hStd_of_isOffB (VB u) MBu (hFrame u).2.2.1 (hSp.2.2.2.2.1 huB) hBu b0
            · rw [if_neg huB] at hBu; rw [hBu]; simp
          have hMBj0 : ∀ a1 a2, MBj (a1, b0) (a2, b0) = 0 := by
            by_cases hjB : j ∈ RB
            · rw [if_pos hjB] at hBj
              exact hStd_of_isOffB (VB j) MBj (hFrame j).2.2.1 (hSp.2.2.2.2.2.1 hjB) hBj b0
            · rw [if_neg hjB] at hBj; rw [hBj]; simp
          let M_offB : PMat := Matrix.of fun p q => if p.2 ≠ q.2 then M p q else 0
          let M_dU : PMat := Matrix.of fun p q =>
            if p.2 = c ∧ q.2 = c then (φu * star φu) * MAu (p.1, b0) (q.1, b0) else 0
          let M_dJ : PMat := Matrix.of fun p q =>
            if p.2 = 1 - c ∧ q.2 = 1 - c then (ψj * star ψj) * MAj (p.1, b0) (q.1, b0) else 0
          refine ⟨M_dU + M_dJ, M_offB, ?_, ?_, ?_⟩
          · ext ⟨a1, b1⟩ ⟨a2, b2⟩
            change M (a1, b1) (a2, b2) = ((M_dU + M_dJ) + M_offB) (a1, b1) (a2, b2)
            simp only [Matrix.add_apply, M_offB, M_dU, M_dJ, Matrix.of_apply]
            by_cases hb : b1 = b2
            · subst hb
              rw [if_neg (not_not.mpr rfl), add_zero]
              rcases qubit_eq_or_one_sub c b1 with hb1 | hb1
              · rw [hb1, if_pos ⟨rfl, rfl⟩, if_neg (fun h => qubit_ne_one_sub c h.1), add_zero]
                rw [(hDiagBlocks a1 a2).1]; dsimp only [Mu]
                rw [hEqU, Matrix.add_apply, hMBu0 a1 a2, add_zero]
              · rw [hb1, if_neg (fun h => (qubit_ne_one_sub c).symm h.1), if_pos ⟨rfl, rfl⟩, zero_add]
                rw [(hDiagBlocks a1 a2).2]; dsimp only [Mj]
                rw [hEqJ, Matrix.add_apply, hMBj0 a1 a2, add_zero]
            · rw [if_pos hb]
              have h1 : ¬ (b1 = c ∧ b2 = c) := fun h => hb (h.1.trans h.2.symm)
              have h2 : ¬ (b1 = 1 - c ∧ b2 = 1 - c) := fun h => hb (h.1.trans h.2.symm)
              simp [h1, h2]
          · by_cases hkRA : k ∈ RA
            · rw [if_pos hkRA]
              have hMdU : IsOffA (UA k) M_dU := by
                by_cases huA : u ∈ RA
                · rw [if_pos huA] at hAu
                  have hAuK : IsOffA (UA k) MAu := by
                    have h1 := isOffA_conj_localB_any (UA u) (UA k) (1 : QMat) MAu hAu
                      (hFrame u).1 (hRA_u huA).2
                    simpa [Matrix.one_kronecker_one] using h1
                  exact hSelectB_isOffA (UA k) c b0 φu MAu hAuK
                · rw [if_neg huA] at hAu
                  have hZ : M_dU = 0 := by ext p q; simp [M_dU, hAu]
                  rw [hZ]; intro _ _ _; simp
              have hMdJ : IsOffA (UA k) M_dJ := by
                by_cases hjA : j ∈ RA
                · rw [if_pos hjA] at hAj
                  have hAjK : IsOffA (UA k) MAj := by
                    have h1 := isOffA_conj_localB_any (UA j) (UA k) (1 : QMat) MAj hAj
                      (hFrame j).1 (hRA_j hjA).2
                    simpa [Matrix.one_kronecker_one] using h1
                  exact hSelectB_isOffA (UA k) (1 - c) b0 ψj MAj hAjK
                · rw [if_neg hjA] at hAj
                  have hZ : M_dJ = 0 := by ext p q; simp [M_dJ, hAj]
                  rw [hZ]; intro _ _ _; simp
              intro a' b1 b2
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hMdU a' b1 b2, hMdJ a' b1 b2, add_zero]
            · rw [if_neg hkRA]
              have huNot : u ∉ RA := fun hu => hkRA (hRA_u hu).1
              have hjNot : j ∉ RA := fun hj => hkRA (hRA_j hj).1
              rw [if_neg huNot] at hAu; rw [if_neg hjNot] at hAj
              ext p q; simp [M_dU, M_dJ, hAu, hAj]
          · rw [if_pos hkRB]
            exact hIsOffB_of_std (VB k) M_offB hVBk fun b' a1 a2 => by simp [M_offB]
  -- Finish via b2r3_3b3_diagZero_false!
  refine b2r3_3b3_diagZero_false ctx H hDiag hNe hKern fun k a b hab => ?_
  rw [hTerm]
  obtain ⟨MA, MB, hEq, hA, hB⟩ := hInd w (fun _ hl => hl) k a b hab
  rw [hEq, Matrix.trace_add]
  have hTrA : MA.trace = 0 := by
    by_cases hk : k ∈ RA
    · rw [if_pos hk] at hA; exact isOffA_trace_zero (UA k) (hFrame k).2.1 MA hA
    · rw [if_neg hk] at hA; rw [hA]; simp
  have hTrB : MB.trace = 0 := by
    by_cases hk : k ∈ RB
    · rw [if_pos hk] at hB; exact isOffB_trace_zero (VB k) (hFrame k).2.2.2 MB hB
    · rw [if_neg hk] at hB; rw [hB]; simp
  rw [hTrA, hTrB, add_zero]

/-! ### Section 4: Law O-5 Bob Mirror (`_B`) & Law SN-2 Same-Site No-Single-Overlap (`A` & `B`) -/

/-- **Law O-5 (`siteB` Mirror via `ctx.swap`):**
For ANY `siteB` split gate `h ∈ ctx.G` and ANY `siteA` split gate `g ∈ ctx.G`,
every `siteA` split pair `(uA, jA)` of `g` cannot straddle `S_B_out(h)` vs local outputs of `h`,
nor equal opposite outputs `(m0, m1)` of a `siteB` split pair of `h` (ZERO `|c₀|`, using `det(diagBlockA0 ω) ≠ 0`). -/
theorem b2r3_3b3_crossSite_splitSet_invariance_B [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hDetA : (diagBlockA0 ctx.ω.matrix).det ≠ 0)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (S_B : Set (Bus B)) (hSB : IsR3SplitOrLocal h S_B)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (uA jA n0 n1 : Bus B) (cA : Qubit) (a0 a1 b0 b1 : ℂ)
    (hjuA : jA ≠ uA) (hn : n0 ≠ n1)
    (ha0 : a0 * star a0 = 1) (ha1 : a1 * star a1 = 1) (hb0 : b0 * star b0 = 1) (hb1 : b1 * star b1 = 1)
    (hOppA : star b1 * a1 = -(star b0 * a0))
    (hGU0 : ∀ b k, g (b, k) (0, uA) = if b = cA ∧ k = n0 then a0 else 0)
    (hGU1 : ∀ b k, g (b, k) (1, uA) = if b = cA ∧ k = n1 then a1 else 0)
    (hGJ0 : ∀ b k, g (b, k) (0, jA) = if b = 1 - cA ∧ k = n0 then b0 else 0)
    (hGJ1 : ∀ b k, g (b, k) (1, jA) = if b = 1 - cA ∧ k = n1 then b1 else 0) :
    (∀ (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
      j ≠ u → m0 ≠ m1 →
      φ0 * star φ0 = 1 → φ1 * star φ1 = 1 → ψ0 * star ψ0 = 1 → ψ1 * star ψ1 = 1 →
      (∀ b k, h (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0) →
      (∀ b k, h (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0) →
      (∀ b k, h (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0) →
      (∀ b k, h (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0) →
      ∀ (x : Bus B) (V : QMat), x ∉ S_B → V * Vᴴ = 1 →
        (∀ c k a, h (c, k) (a, x) = if k = jA then V c a else 0) →
        uA ≠ m0 ∧ uA ≠ m1) ∧
    (∀ (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ),
      j ≠ u → m0 ≠ m1 →
      φ0 * star φ0 = 1 → φ1 * star φ1 = 1 → ψ0 * star ψ0 = 1 → ψ1 * star ψ1 = 1 →
      (∀ b k, h (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0) →
      (∀ b k, h (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0) →
      (∀ b k, h (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0) →
      (∀ b k, h (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0) →
      ¬ (uA = m0 ∧ jA = m1)) := by
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hhSwap : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA h) = localLiftB h := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
      simp [swapWholeMatrix, swapWholeEquiv]
    rw [hEq]; exact hh
  have hgSwap : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftB g) = localLiftA g := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
      simp [swapWholeMatrix, swapWholeEquiv]
    rw [hEq]; exact hg
  have hEqBSwap : ∀ a c : Qubit,
      ctx.swap.ω.matrix (a, 0) (c, 0) = ctx.swap.ω.matrix (a, 1) (c, 1) :=
    fun a c => by simpa [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] using hEqA a c
  have hDetBSwap : (diagBlockB0 ctx.swap.ω.matrix).det ≠ 0 := by
    have hEq : diagBlockB0 ctx.swap.ω.matrix = diagBlockA0 ctx.ω.matrix := by
      ext a c; simp [diagBlockB0, diagBlockA0, QuantumContext.swap, Density.reindex,
        Matrix.submatrix_apply]
    rw [hEq]; exact hDetA
  exact b2r3_3b3_crossSite_splitSet_invariance ctx.swap H hH hDiag hNe hKernSwap hEqBSwap hDetBSwap
    h hhSwap S_B hSB g hgSwap uA jA n0 n1 cA a0 a1 b0 b1 hjuA hn ha0 ha1 hb0 hb1 hOppA
    hGU0 hGU1 hGJ0 hGJ1

/-- **Law SN-2 (`siteA` Same-Site No-Single-Overlap — ZERO `|c₀|`, ZERO `det`, ZERO `K_A`):**
For ANY two `siteA` gates `g₁, g₂ ∈ ctx.G` (`IsR3SplitOrLocal g₁ S₁`, `IsR3SplitOrLocal g₂ S₂`),
if `{m0, m1}` is a split output pair of `g₁` and `m0 ∉ S₂` (local in `g₂`), then `m1 ∉ S₂`!
Uses ONLY Law SN-1 (`b2r3_3b3_superNova_asym_false`), `hEqA`, `Tr(ω) = 1`, and unitary orthogonality! -/
theorem b2r3_3b3_splitA_no_single_overlap [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (g₁ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hU0 : ∀ b k, g₁ (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0)
    (hU1 : ∀ b k, g₁ (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0)
    (hJ0 : ∀ b k, g₁ (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0)
    (hJ1 : ∀ b k, g₁ (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0)
    (g₂ : SiteGate B) (hg₂ : localLiftA g₂ ∈ ctx.G) (S₂ : Set (Bus B)) (hS₂ : IsR3SplitOrLocal g₂ S₂)
    (hm0_loc : m0 ∉ S₂) :
    m1 ∉ S₂ := by
  intro hm1_sp
  have hg1r : g₁ * g₁ᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g₁ (ctx.hG_unit _ hg₁).1)
  have hg2r : g₂ * g₂ᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g₂ (ctx.hG_unit _ hg₂).1)
  obtain ⟨m0', U, _hUl, hUr, hColM0⟩ := hS₂.1 m0 hm0_loc
  obtain ⟨z, c₂, n0, n1, a0, a1, b0, b1, hzm1, _hzS, hn, ha0, ha1, hb0, hb1, _hOpp₂,
    hG2_m1_0, hG2_m1_1, hG2_z_0, hG2_z_1⟩ := hS₂.2 m1 hm1_sp
  -- Helper: unitary row saturation for any SiteGate
  have hRowSat : ∀ (g : SiteGate B), g * gᴴ = 1 → ∀ (r z₀ : Qubit × Bus B),
      g r z₀ * star (g r z₀) = 1 → ∀ z' ≠ z₀, g r z' = 0 := by
    intro g hgr r z₀ h1 z' hz'
    have hRowNorm : ∑ w : Qubit × Bus B, g r w * star (g r w) = 1 := by
      have h := congrFun (congrFun hgr r) r
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), h1] at hRowNorm
    have hRest0 : ∑ w ∈ Finset.univ.erase z₀, (g r w * star (g r w)).re = 0 := by
      have h' : ∑ w ∈ Finset.univ.erase z₀, g r w * star (g r w) = 0 :=
        add_left_cancel (hRowNorm.trans (add_zero 1).symm)
      simpa using congrArg Complex.re h'
    have hnn : ∀ w ∈ Finset.univ.erase z₀, 0 ≤ (g r w * star (g r w)).re := fun w _ => by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add]; nlinarith
    have hTerm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hRest0 z'
      (Finset.mem_erase.mpr ⟨hz', Finset.mem_univ _⟩)
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add] at hTerm
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  -- Helper: g₂ row (c, m0') is supported ONLY on m0
  have hG2_row_m0' : ∀ c a y, y ≠ m0 → g₂ (c, m0') (a, y) = 0 := by
    intro c a y hym0
    have hRowNorm : ∑ w : Qubit × Bus B, g₂ (c, m0') w * star (g₂ (c, m0') w) = 1 := by
      have h := congrFun (congrFun hg2r (c, m0')) (c, m0')
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hM0Norm : ∑ a' : Qubit, g₂ (c, m0') (a', m0) * star (g₂ (c, m0') (a', m0)) = 1 := by
      have h := congrFun (congrFun hUr c) c
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hColM0] using h
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ m0), hM0Norm] at hRowNorm
    have hRest : ∑ y' ∈ Finset.univ.erase m0, ∑ a' : Qubit,
        (g₂ (c, m0') (a', y') * star (g₂ (c, m0') (a', y'))).re = 0 := by
      have h1 : ∑ y' ∈ Finset.univ.erase m0, ∑ a' : Qubit,
          g₂ (c, m0') (a', y') * star (g₂ (c, m0') (a', y')) = 0 :=
        add_left_cancel (hRowNorm.trans (add_zero 1).symm)
      simpa using congrArg Complex.re h1
    have hnn1 : ∀ y' ∈ Finset.univ.erase m0,
        0 ≤ ∑ a' : Qubit, (g₂ (c, m0') (a', y') * star (g₂ (c, m0') (a', y'))).re := fun y' _ =>
      Finset.sum_nonneg fun a' _ => by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add]; nlinarith
    have hY := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hRest y
      (Finset.mem_erase.mpr ⟨hym0, Finset.mem_univ _⟩)
    have hnn2 : ∀ a' ∈ (Finset.univ : Finset Qubit),
        0 ≤ (g₂ (c, m0') (a', y) * star (g₂ (c, m0') (a', y))).re := fun a' _ => by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add]; nlinarith
    have hA := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hY a (Finset.mem_univ a)
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add] at hA
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  -- m0' ≠ n0 and m0' ≠ n1
  have hm0'_ne_n0 : m0' ≠ n0 := by
    intro hEq; subst hEq
    have hZero : ∀ a : Qubit, U c₂ a = 0 := fun a => by
      have h1 := hRowSat g₂ hg2r (c₂, m0') (0, m1)
        (by rw [hG2_m1_0, if_pos ⟨rfl, rfl⟩]; exact ha0) (a, m0)
        (fun h => hm (congrArg Prod.snd h))
      simpa [hColM0] using h1
    have h1 := congrFun (congrFun hUr c₂) c₂
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hZero] at h1
  have hm0'_ne_n1 : m0' ≠ n1 := by
    intro hEq; subst hEq
    have hZero : ∀ a : Qubit, U c₂ a = 0 := fun a => by
      have h1 := hRowSat g₂ hg2r (c₂, m0') (1, m1)
        (by rw [hG2_m1_1, if_pos ⟨rfl, rfl⟩]; exact ha1) (a, m0)
        (fun h => hm (congrArg Prod.snd h))
      simpa [hColM0] using h1
    have h1 := congrFun (congrFun hUr c₂) c₂
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hZero] at h1
  -- g₁ row (p, m0) vanishes on ALL (1, w), and on (0, w) ONLY hits (cu, u) or (1-cu, j)
  have hG1_m0_1 : ∀ p w, g₁ (p, m0) (1, w) = 0 := by
    intro p w
    rcases qubit_eq_or_one_sub cu p with hp | hp
    · rw [hp]
      exact hRowSat g₁ hg1r (cu, m0) (0, u) (by rw [hU0, if_pos ⟨rfl, rfl⟩]; exact hφ0) (1, w)
        (fun h => one_ne_zero (congrArg Prod.fst h))
    · rw [hp]
      exact hRowSat g₁ hg1r (1 - cu, m0) (0, j) (by rw [hJ0, if_pos ⟨rfl, rfl⟩]; exact hψ0) (1, w)
        (fun h => one_ne_zero (congrArg Prod.fst h))
  have hG1_m0_0_other : ∀ p w, w ≠ u → w ≠ j → g₁ (p, m0) (0, w) = 0 := by
    intro p w hwu hwj
    rcases qubit_eq_or_one_sub cu p with hp | hp
    · rw [hp]
      exact hRowSat g₁ hg1r (cu, m0) (0, u) (by rw [hU0, if_pos ⟨rfl, rfl⟩]; exact hφ0) (0, w)
        (fun h => hwu (congrArg Prod.snd h))
    · rw [hp]
      exact hRowSat g₁ hg1r (1 - cu, m0) (0, j) (by rw [hJ0, if_pos ⟨rfl, rfl⟩]; exact hψ0) (0, w)
        (fun h => hwj (congrArg Prod.snd h))
  -- Build O₁ = g₁ * ((E01 ⊗ 1) ⊗ 1) * g₁ᴴ and V = g₂ * O₁ * g₂ᴴ ∈ InSignedPacketSpan ctx
  let O₁ : Gate B :=
    localLiftA g₁ * ((matE01 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA g₁)ᴴ
  let V : Gate B := localLiftA g₂ * O₁ * (localLiftA g₂)ᴴ
  have hV_in : InSignedPacketSpan ctx V :=
    InSignedPacketSpan.conj_adj hg₂ (InSignedPacketSpan.conj_adj hg₁
      (InSignedPacketSpan.matter (matE01 ⊗ₖ (1 : QMat))))
  -- O₁(_, m0) = 0 identically!
  have hO1_right_m0 : ∀ x p1 b1 p2 b2, O₁ ((p1, b1), x) ((p2, b2), m0) = 0 := by
    intro x p1 b1 p2 b2
    simp only [O₁, liftA_conj_E01_apply, hG1_m0_1, star_zero, mul_zero, Finset.sum_const_zero]
  -- O₁(m0, y) vanishes for y ≠ m1, and at y = m1 is diagonal in (p1, p2) with unit phases!
  let α0 : ℂ := if cu = 0 then φ0 * star φ1 else ψ0 * star ψ1
  let α1 : ℂ := if cu = 0 then ψ0 * star ψ1 else φ0 * star φ1
  have hα0_ne : α0 ≠ 0 := by
    rcases qubit_cases cu with rfl | rfl
    · simp only [α0, ↓reduceIte]
      exact mul_ne_zero (unit_mul_ne_zero hφ0) (star_ne_zero.mpr (unit_mul_ne_zero hφ1))
    · simp only [α0, one_ne_zero, ↓reduceIte]
      exact mul_ne_zero (unit_mul_ne_zero hψ0) (star_ne_zero.mpr (unit_mul_ne_zero hψ1))
  have hα1_ne : α1 ≠ 0 := by
    rcases qubit_cases cu with rfl | rfl
    · simp only [α1, ↓reduceIte]
      exact mul_ne_zero (unit_mul_ne_zero hψ0) (star_ne_zero.mpr (unit_mul_ne_zero hψ1))
    · simp only [α1, one_ne_zero, ↓reduceIte]
      exact mul_ne_zero (unit_mul_ne_zero hφ0) (star_ne_zero.mpr (unit_mul_ne_zero hφ1))
  have hO1_left_m0 : ∀ y p1 b1 p2 b2,
      O₁ ((p1, b1), m0) ((p2, b2), y) =
      if y = m1 ∧ b1 = b2 ∧ p1 = p2 then (if p2 = 0 then α0 else α1) else 0 := by
    intro y p1 b1 p2 b2
    simp only [O₁, liftA_conj_E01_apply, Matrix.one_apply]
    have hSum : (∑ w : Bus B, g₁ (p1, m0) (0, w) * star (g₁ (p2, y) (1, w))) =
        g₁ (p1, m0) (0, u) * star (g₁ (p2, y) (1, u)) +
        g₁ (p1, m0) (0, j) * star (g₁ (p2, y) (1, j)) := by
      rw [← Finset.sum_subset (s₁ := ({u, j} : Finset (Bus B))) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hju.symm]
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hG1_m0_0_other p1 w hw.1 hw.2, zero_mul]
    rw [hSum, hU0, hU1, hJ0, hJ1]
    by_cases hym1 : y = m1
    · subst hym1
      by_cases hbb : b1 = b2
      · subst hbb
        rcases qubit_cases cu with rfl | rfl <;>
          rcases qubit_cases p1 with rfl | rfl <;>
          rcases qubit_cases p2 with rfl | rfl <;>
          simp [α0, α1]
      · simp [hbb]
    · simp [hym1]
  -- Reverse entries CO(V) n0 m0' = 0 and CO(V) n1 m0' = 0
  have hRev_zero : ∀ n : Bus B, compressedObservable ctx.ω.matrix V n m0' = 0 := by
    intro n
    have hBlk : columnBlock V n m0' = 0 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      change V ((a1, b1), n) ((a2, b2), m0') = 0
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun d2 _ => Finset.sum_eq_zero fun z2 _ => ?_
      by_cases hz2 : z2 = m0
      · subst z2
        have hIn : (∑ x : Whole (Bus B), localLiftA g₂ ((a1, b1), n) x * O₁ x ((c2, d2), m0)) = 0 :=
          Finset.sum_eq_zero fun ⟨⟨p1, q1⟩, x⟩ _ => by rw [hO1_right_m0, mul_zero]
        rw [hIn, zero_mul]
      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hG2_row_m0' a2 c2 z2 hz2]
    simp [compressedObservable, hBlk]
  -- By Law SN-1, CO(V) m0' n0 = 0 and CO(V) m0' n1 = 0!
  have hFwd_n0 : compressedObservable ctx.ω.matrix V m0' n0 = 0 := by
    by_contra hNz
    exact b2r3_3b3_superNova_asym_false ctx H hH hDiag hNe hKern V hV_in m0' n0 hm0'_ne_n0 hNz
      (hRev_zero n0)
  have hFwd_n1 : compressedObservable ctx.ω.matrix V m0' n1 = 0 := by
    by_contra hNz
    exact b2r3_3b3_superNova_asym_false ctx H hH hDiag hNe hKern V hV_in m0' n1 hm0'_ne_n1 hNz
      (hRev_zero n1)
  -- Evaluate V ((a1, b1), m0') ((a2, b2), n0) and ((a2, b2), n1)
  have hV_m0'_n : ∀ (n : Bus B) (q : Qubit) (aq : ℂ),
      (∀ b y, g₂ (b, n) (q, y) = if b = c₂ ∧ y = m1 then aq else
        if b = 1 - c₂ ∧ y = z then (if q = 0 then b0 else b1) else 0) →
      (∀ b y, g₂ (b, n) (1 - q, y) = 0) →
      ∀ a1 b1 a2 b2 : Qubit,
      V ((a1, b1), m0') ((a2, b2), n) =
        if a2 = c₂ ∧ b1 = b2 then ((if q = 0 then α0 else α1) * star aq) * U a1 q else 0 := by
    intro n q aq hRowQ hRowOther a1 b1 a2 b2
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hIn (c' d' : Qubit) (z' : Bus B) :
        (∑ x : Whole (Bus B), localLiftA g₂ ((a1, b1), m0') x * O₁ x ((c', d'), z')) =
        if z' = m1 ∧ b1 = d' then U a1 c' * (if c' = 0 then α0 else α1) else 0 := by
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
        Finset.sum_eq_single m0]
      · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single c']
        · rw [Finset.sum_eq_single b1]
          · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, ↓reduceIte, hColM0, hO1_left_m0]
            by_cases hzm : z' = m1 ∧ b1 = d'
            · simp [hzm]
            · simp [hzm]
          · intro d1 _ hd1; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hd1]
          · simp
        · intro c1 _ hc1
          refine Finset.sum_eq_zero fun d1 _ => by simp [hO1_left_m0, hc1]
        · simp
      · intro x _ hxm0
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        refine Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun d1 _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hG2_row_m0' a1 c1 x hxm0]
      · simp
    simp_rw [hIn]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single b2]
      · rw [Finset.sum_eq_single m1]
        · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, ↓reduceIte, hRowQ]
          by_cases ha2 : a2 = c₂
          · subst ha2
            by_cases hbb : b1 = b2
            · subst hbb; simp; ring
            · simp [hbb]
          · simp [ha2, Ne.symm hzm1]
        · intro z' _ hzm'; simp [hzm']
        · simp
      · intro d' _ hd'; refine Finset.sum_eq_zero fun z' _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hd']
      · simp
    · intro c' _ hc'
      have hc'Eq : c' = 1 - q := by
        rcases qubit_eq_or_one_sub q c' with h | h
        · exact (hc' h).elim
        · exact h
      subst hc'Eq
      refine Finset.sum_eq_zero fun d' _ => Finset.sum_eq_zero fun z' _ => by
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hRowOther]
    · simp
  -- Row support of g₂ at n0 and n1
  have hRowN0_0 : ∀ b y, g₂ (b, n0) (0, y) = if b = c₂ ∧ y = m1 then a0 else
      if b = 1 - c₂ ∧ y = z then b0 else 0 := by
    intro b y
    by_cases hym1 : y = m1
    · subst hym1; rw [hG2_m1_0]; simp [Ne.symm hzm1]
    · by_cases hyz : y = z
      · subst hyz; rw [hG2_z_0]; simp [hzm1]
      · rw [if_neg (fun h => hym1 h.2), if_neg (fun h => hyz h.2)]
        rcases qubit_eq_or_one_sub c₂ b with hb | hb
        · rw [hb]; exact hRowSat g₂ hg2r (c₂, n0) (0, m1)
            (by rw [hG2_m1_0, if_pos ⟨rfl, rfl⟩]; exact ha0) (0, y) (fun h => hym1 (congrArg Prod.snd h))
        · rw [hb]; exact hRowSat g₂ hg2r (1 - c₂, n0) (0, z)
            (by rw [hG2_z_0, if_pos ⟨rfl, rfl⟩]; exact hb0) (0, y) (fun h => hyz (congrArg Prod.snd h))
  have hRowN0_1 : ∀ b y, g₂ (b, n0) (1, y) = 0 := by
    intro b y
    rcases qubit_eq_or_one_sub c₂ b with hb | hb
    · rw [hb]; exact hRowSat g₂ hg2r (c₂, n0) (0, m1)
        (by rw [hG2_m1_0, if_pos ⟨rfl, rfl⟩]; exact ha0) (1, y) (fun h => one_ne_zero (congrArg Prod.fst h))
    · rw [hb]; exact hRowSat g₂ hg2r (1 - c₂, n0) (0, z)
        (by rw [hG2_z_0, if_pos ⟨rfl, rfl⟩]; exact hb0) (1, y) (fun h => one_ne_zero (congrArg Prod.fst h))
  have hRowN1_1 : ∀ b y, g₂ (b, n1) (1, y) = if b = c₂ ∧ y = m1 then a1 else
      if b = 1 - c₂ ∧ y = z then b1 else 0 := by
    intro b y
    by_cases hym1 : y = m1
    · subst hym1; rw [hG2_m1_1]; simp [Ne.symm hzm1]
    · by_cases hyz : y = z
      · subst hyz; rw [hG2_z_1]; simp [hzm1]
      · rw [if_neg (fun h => hym1 h.2), if_neg (fun h => hyz h.2)]
        rcases qubit_eq_or_one_sub c₂ b with hb | hb
        · rw [hb]; exact hRowSat g₂ hg2r (c₂, n1) (1, m1)
            (by rw [hG2_m1_1, if_pos ⟨rfl, rfl⟩]; exact ha1) (1, y) (fun h => hym1 (congrArg Prod.snd h))
        · rw [hb]; exact hRowSat g₂ hg2r (1 - c₂, n1) (1, z)
            (by rw [hG2_z_1, if_pos ⟨rfl, rfl⟩]; exact hb1) (1, y) (fun h => hyz (congrArg Prod.snd h))
  have hRowN1_0 : ∀ b y, g₂ (b, n1) (0, y) = 0 := by
    intro b y
    rcases qubit_eq_or_one_sub c₂ b with hb | hb
    · rw [hb]; exact hRowSat g₂ hg2r (c₂, n1) (1, m1)
        (by rw [hG2_m1_1, if_pos ⟨rfl, rfl⟩]; exact ha1) (0, y) (fun h => zero_ne_one (congrArg Prod.fst h))
    · rw [hb]; exact hRowSat g₂ hg2r (1 - c₂, n1) (1, z)
        (by rw [hG2_z_1, if_pos ⟨rfl, rfl⟩]; exact hb1) (0, y) (fun h => zero_ne_one (congrArg Prod.fst h))
  have hV0 := hV_m0'_n n0 0 a0 (by simpa using hRowN0_0) (by simpa using hRowN0_1)
  have hV1 := hV_m0'_n n1 1 a1 (by simpa using hRowN1_1) (by simpa using hRowN1_0)
  -- Extract linear equations on T_diag and T_off!
  let T_diag : ℂ := ∑ b : Qubit, ctx.ω.matrix (c₂, b) (c₂, b)
  let T_off : ℂ := ∑ b : Qubit, ctx.ω.matrix (c₂, b) (1 - c₂, b)
  have hLin (n : Bus B) (q : Qubit) (c_sc : ℂ) (hc_ne : c_sc ≠ 0)
      (hCO : compressedObservable ctx.ω.matrix V m0' n = 0)
      (hV : ∀ a1 b1 a2 b2 : Qubit,
        V ((a1, b1), m0') ((a2, b2), n) = if a2 = c₂ ∧ b1 = b2 then c_sc * U a1 q else 0) :
      U c₂ q * T_diag + U (1 - c₂) q * T_off = 0 := by
    have hExp : compressedObservable ctx.ω.matrix V m0' n =
        c_sc * (U c₂ q * T_diag + U (1 - c₂) q * T_off) := by
      simp only [compressedObservable, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        columnBlock, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c₂]
      · have hIn (b2 : Qubit) :
            (∑ a1 : Qubit, ∑ b1 : Qubit,
              ctx.ω.matrix (c₂, b2) (a1, b1) * V ((a1, b1), m0') ((c₂, b2), n)) =
            c_sc * (U c₂ q * ctx.ω.matrix (c₂, b2) (c₂, b2) +
                    U (1 - c₂) q * ctx.ω.matrix (c₂, b2) (1 - c₂, b2)) := by
          have hSplit (a1 : Qubit) :
              (∑ b1 : Qubit, ctx.ω.matrix (c₂, b2) (a1, b1) * V ((a1, b1), m0') ((c₂, b2), n)) =
              ctx.ω.matrix (c₂, b2) (a1, b2) * (c_sc * U a1 q) := by
            rw [Finset.sum_eq_single b2]
            · rw [hV a1 b2 c₂ b2, if_pos ⟨rfl, rfl⟩]
            · intro b1 _ hb1; rw [hV a1 b1 c₂ b2, if_neg (fun h => hb1 h.2), mul_zero]
            · simp
          simp_rw [hSplit]
          rcases qubit_cases c₂ with rfl | rfl <;> simp [Fin.sum_univ_two] <;> ring
        simp_rw [hIn]
        dsimp only [T_diag, T_off]
        simp only [Fin.sum_univ_two]; ring
      · intro a2 _ ha2
        refine Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ => by
          rw [hV a1 b1 a2 b2, if_neg (fun h => ha2 h.1), mul_zero]
      · simp
    rw [hExp] at hCO
    exact (mul_eq_zero.mp hCO).resolve_left hc_ne
  have hEq0 : U c₂ 0 * T_diag + U (1 - c₂) 0 * T_off = 0 :=
    hLin n0 0 (α0 * star a0) (mul_ne_zero hα0_ne (star_ne_zero.mpr (unit_mul_ne_zero ha0))) hFwd_n0
      (by simpa using hV0)
  have hEq1 : U c₂ 1 * T_diag + U (1 - c₂) 1 * T_off = 0 :=
    hLin n1 1 (α1 * star a1) (mul_ne_zero hα1_ne (star_ne_zero.mpr (unit_mul_ne_zero ha1))) hFwd_n1
      (by simpa using hV1)
  have hU_norm : U c₂ 0 * star (U c₂ 0) + U c₂ 1 * star (U c₂ 1) = 1 := by
    have h := congrFun (congrFun hUr c₂) c₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hU_orth : U (1 - c₂) 0 * star (U c₂ 0) + U (1 - c₂) 1 * star (U c₂ 1) = 0 := by
    have h := congrFun (congrFun hUr (1 - c₂)) c₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      (qubit_ne_one_sub c₂).symm] using h
  have hTdiag0 : T_diag = 0 := by
    linear_combination star (U c₂ 0) * hEq0 + star (U c₂ 1) * hEq1 -
      T_diag * hU_norm - T_off * hU_orth
  have hTdiag_half : T_diag = (1 / 2 : ℂ) := by
    have hHalf := diagBlockA0_trace_eq_half ctx.ω.matrix ctx.ω.trace_one hEqA
    have hEqT : T_diag = (diagBlockA0 ctx.ω.matrix).trace := by
      dsimp only [T_diag, diagBlockA0, Matrix.trace, Matrix.diag_apply]
      rcases qubit_cases c₂ with rfl | rfl
      · rfl
      · refine Finset.sum_congr rfl fun b _ => (hEqA b b).symm
    rw [hEqT, hHalf]
  rw [hTdiag_half] at hTdiag0
  norm_num at hTdiag0

/-- **Law SN-2 (`siteB` Mirror via `ctx.swap`):**
For ANY two `siteB` gates `h₁, h₂ ∈ ctx.G`, if `{m0, m1}` is a split output pair of `h₁` and
`m0 ∉ S₂` (local in `h₂`), then `m1 ∉ S₂`! -/
theorem b2r3_3b3_splitB_no_single_overlap [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (h₁ : SiteGate B) (hh₁ : localLiftB h₁ ∈ ctx.G)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hU0 : ∀ b k, h₁ (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0)
    (hU1 : ∀ b k, h₁ (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0)
    (hJ0 : ∀ b k, h₁ (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0)
    (hJ1 : ∀ b k, h₁ (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0)
    (h₂ : SiteGate B) (hh₂ : localLiftB h₂ ∈ ctx.G) (S₂ : Set (Bus B)) (hS₂ : IsR3SplitOrLocal h₂ S₂)
    (hm0_loc : m0 ∉ S₂) :
    m1 ∉ S₂ := by
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hh1Swap : localLiftA h₁ ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h₁) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA h₁) = localLiftB h₁ := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩; simp [swapWholeMatrix, swapWholeEquiv]
    rw [hEq]; exact hh₁
  have hh2Swap : localLiftA h₂ ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h₂) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA h₂) = localLiftB h₂ := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩; simp [swapWholeMatrix, swapWholeEquiv]
    rw [hEq]; exact hh₂
  have hEqASwap : ∀ b d : Qubit,
      ctx.swap.ω.matrix (0, b) (0, d) = ctx.swap.ω.matrix (1, b) (1, d) :=
    fun b d => by simpa [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] using hEqB b d
  exact b2r3_3b3_splitA_no_single_overlap ctx.swap H hH hDiag hNe hKernSwap hEqASwap
    h₁ hh1Swap u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1
    h₂ hh2Swap S₂ hS₂ hm0_loc

/-! ### Section 5: Localized Non-Partner Monomiality (`b2r3_3b3_nonPartner_monomial`) & Upgraded Cell-1 Return -/

/-- Pure `2 × 2` unitary lemma: if `(Uᴴ * matZ2 * U) cu (1 - cu) = 0`, then `IsZNorm2 U`! -/
private lemma isZNorm2_of_conj_matZ2_offdiag_zero (U : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (cu : Qubit)
    (hOff : (Uᴴ * matZ2 * U) cu (1 - cu) = 0) :
    IsZNorm2 U := by
  have hOrth : star (U 0 cu) * U 0 (1 - cu) + star (U 1 cu) * U 1 (1 - cu) = 0 := by
    have h := congrFun (congrFun hUl cu) (1 - cu)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, qubit_ne_one_sub cu] using h
  have hDiff : star (U 0 cu) * U 0 (1 - cu) - star (U 1 cu) * U 1 (1 - cu) = 0 := by
    have hExp : (Uᴴ * matZ2 * U) cu (1 - cu) =
        star (U 0 cu) * U 0 (1 - cu) - star (U 1 cu) * U 1 (1 - cu) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, matZ2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rwa [hExp] at hOff
  have hProd0 : star (U 0 cu) * U 0 (1 - cu) = 0 := by linear_combination (hOrth + hDiff) / 2
  have hRow0 : U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1) = 1 := by
    have h := congrFun (congrFun hUr 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hCol0 : star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 = 1 := by
    have h := congrFun (congrFun hUl 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hCol1 : star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1 = 1 := by
    have h := congrFun (congrFun hUl 1) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hEq0 : ∀ z : ℂ, star z * z = 0 → z = 0 := fun z hz => by
    have hre := congrArg Complex.re hz
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add, Complex.zero_re] at hre
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  have h00_or_01 : U 0 0 = 0 ∨ U 0 1 = 0 := by
    rcases mul_eq_zero.mp hProd0 with h1 | h2
    · rcases qubit_cases cu with rfl | rfl
      · exact Or.inl (star_eq_zero.mp h1)
      · exact Or.inr (star_eq_zero.mp h1)
    · rcases qubit_cases cu with rfl | rfl
      · exact Or.inr h2
      · exact Or.inl h2
  rcases h00_or_01 with h00 | h01
  · rw [h00, zero_mul, zero_add] at hRow0
    have h11 : U 1 1 = 0 := hEq0 _ (by linear_combination hCol1 - hRow0)
    exact Or.inl ⟨h00, h11⟩
  · rw [h01, zero_mul, add_zero] at hRow0
    have h10 : U 1 0 = 0 := hEq0 _ (by linear_combination hCol0 - hRow0)
    exact Or.inr ⟨h01, h10⟩

/-- **Localized `Z_A ⊗ (Q_{n0} + Q_{n1})` Non-Partner Monomiality (`siteA`):**
If `g₁` is a `siteA` split with output pair `{m0, m1}` (from `(u, j)`), `g₂` is a `siteA` split
with input pair `{n0, n1}` (to `(p0, p1)`), and `lA` is ANY pure-local `siteA` gate (`IsR3SplitOrLocal lA ∅`)
mapping `m0 ↦ n0` with Alice unitary `U m0` and `m1 ↦ σ m1 ≠ n1`, then **`IsZNorm2 (U m0)`** holds
unconditionally (ZERO dependence on other split pairs of `g₁` or `g₂`, ZERO `det`, ZERO `K_A`!)! -/
theorem b2r3_3b3_nonPartner_monomial [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (g₁ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (S₁ : Set (Bus B)) (hS₁ : IsR3SplitOrLocal g₁ S₁)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (_hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (_hψ1 : ψ1 * star ψ1 = 1)
    (hU0 : ∀ b k, g₁ (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0)
    (hU1 : ∀ b k, g₁ (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0)
    (hJ0 : ∀ b k, g₁ (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0)
    (hJ1 : ∀ b k, g₁ (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0)
    (g₂ : SiteGate B) (hg₂ : localLiftA g₂ ∈ ctx.G)
    (n0 n1 p0 p1 : Bus B) (c₂ : Qubit) (a0 a1 b0 b1 : ℂ)
    (hn : n0 ≠ n1)
    (ha0 : a0 * star a0 = 1) (ha1 : a1 * star a1 = 1) (hb0 : b0 * star b0 = 1) (hb1 : b1 * star b1 = 1)
    (hG2_0 : g₂ (c₂, p0) (0, n0) = a0) (hG2_1 : g₂ (c₂, p1) (1, n0) = a1)
    (hG2_2 : g₂ (1 - c₂, p0) (0, n1) = b0) (hG2_3 : g₂ (1 - c₂, p1) (1, n1) = b1)
    (lA : SiteGate B) (hlA : localLiftA lA ∈ ctx.G)
    (σ : Bus B → Bus B) (U : Bus B → QMat)
    (hσ : Function.Injective σ)
    (hU : ∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1)
    (hColL : ∀ x b k a, lA (b, k) (a, x) = if k = σ x then U x b a else 0)
    (hMap0 : σ m0 = n0) (hNotPartner : σ m1 ≠ n1) :
    IsZNorm2 (U m0) := by
  have hg2r : g₂ * g₂ᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g₂ (ctx.hG_unit _ hg₂).1)
  have hBij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ
  obtain ⟨k₁, hk₁⟩ := hBij.2 n1
  have hk1_ne_m0 : k₁ ≠ m0 := fun h => hn (hMap0.symm.trans (h ▸ hk₁))
  have hk1_ne_m1 : k₁ ≠ m1 := fun h => hNotPartner (h ▸ hk₁)
  -- O_end = Z_A ⊗ (Q_{n0} + Q_{n1}) ∈ InSignedPacketSpan ctx
  let O_end : Gate B := siteZA ⊗ₖ (Matrix.single n0 n0 (1 : ℂ) + Matrix.single n1 n1 (1 : ℂ))
  have hOend_in : InSignedPacketSpan ctx O_end := by
    dsimp only [O_end]
    rw [← splitA_pullback_proj_sub g₂ hg2r n0 n1 p0 p1 hn c₂ a0 a1 b0 b1
      ha0 ha1 hb0 hb1 hG2_0 hG2_1 hG2_2 hG2_3]
    exact InSignedPacketSpan.conj hg₂ ((InSignedPacketSpan.pop p0).sub (InSignedPacketSpan.pop p1))
  let O_mid : Gate B := (localLiftA lA)ᴴ * O_end * localLiftA lA
  let V : Gate B := (localLiftA g₁)ᴴ * O_mid * localLiftA g₁
  have hV_in : InSignedPacketSpan ctx V :=
    InSignedPacketSpan.conj hg₁ (InSignedPacketSpan.conj hlA hOend_in)
  -- Evaluate O_mid explicitly: strictly bus-diagonal, supported ONLY on {m0, k₁}!
  have hOmid_apply : ∀ a1 b1 a2 b2 : Qubit, ∀ x y : Bus B,
      O_mid ((a1, b1), x) ((a2, b2), y) =
      if x = y ∧ (x = m0 ∨ x = k₁) ∧ b1 = b2 then
        ((U x)ᴴ * matZ2 * U x) a1 a2
      else 0 := by
    intro a1 b1 a2 b2 x y
    simp only [O_mid, O_end, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
      Finset.sum_eq_single (σ y)]
    · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm,
        Finset.sum_eq_single b2]
      · have hIn (c2 : Qubit) :
            (∑ p : Whole (Bus B),
              star (localLiftA lA p ((a1, b1), x)) *
                (siteZA ⊗ₖ (Matrix.single n0 n0 (1 : ℂ) + Matrix.single n1 n1 (1 : ℂ))) p
                  ((c2, b2), σ y)) =
            if σ x = σ y ∧ (σ y = n0 ∨ σ y = n1) ∧ b1 = b2 then
              star (U x c2 a1) * (if c2 = 0 then (1 : ℂ) else -1)
            else 0 := by
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
            Finset.sum_eq_single (σ y)]
          · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
              Finset.sum_eq_single c2, Finset.sum_eq_single b2]
            · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, hColL, Matrix.kroneckerMap_apply,
                Matrix.add_apply, Matrix.single_apply, siteZA]
              by_cases hxy : σ x = σ y
              · by_cases hbb : b1 = b2
                · subst hbb
                  by_cases hy0 : σ y = n0
                  · rcases qubit_cases c2 with rfl | rfl <;> simp [hxy, hy0, hn.symm]
                  · by_cases hy1 : σ y = n1
                    · rcases qubit_cases c2 with rfl | rfl <;> simp [hxy, hy1, hn]
                    · simp [hy0, hy1, Ne.symm hy0, Ne.symm hy1]
                · simp [hbb, Ne.symm hbb]
              · simp [hxy, Ne.symm hxy]
            · intro d1 _ hd1; simp [siteZA, Matrix.kroneckerMap_apply, hd1]
            · simp
            · intro c1 _ hc1
              refine Finset.sum_eq_zero fun d1 _ => by
                rcases qubit_cases c1 with rfl | rfl <;> rcases qubit_cases c2 with rfl | rfl <;>
                  simp_all [siteZA, Matrix.kroneckerMap_apply]
            · simp
          · intro z1 _ hz1
            rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            refine Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun d1 _ => by
              simp [Matrix.kroneckerMap_apply, Matrix.add_apply,
                show ∀ t : Bus B, ¬ (t = z1 ∧ t = σ y) from fun t ht => hz1 (ht.1.symm.trans ht.2)]
          · simp
        simp_rw [hIn]
        have hEqx : (σ x = σ y) ↔ x = y := ⟨fun h => hσ h, congrArg σ⟩
        have hOr : (σ y = n0 ∨ σ y = n1) ↔ (y = m0 ∨ y = k₁) := by
          rw [← hMap0, ← hk₁]; constructor
          · rintro (h | h); exact Or.inl (hσ h); exact Or.inr (hσ h)
          · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr rfl
        by_cases hcond : x = y ∧ (x = m0 ∨ x = k₁) ∧ b1 = b2
        · rcases hcond with ⟨rfl, hx, rfl⟩
          rw [if_pos ⟨rfl, hx, rfl⟩]
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, hColL, ↓reduceIte,
            hOr.mpr hx, true_and, Fin.sum_univ_two, one_ne_zero, matZ2,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun c2 _ => ?_
          have hNeg : ¬ (σ x = σ y ∧ (σ y = n0 ∨ σ y = n1) ∧ b1 = b2) := by
            intro h; apply hcond
            have hxy : x = y := hEqx.mp h.1
            subst hxy
            exact ⟨rfl, hOr.mp h.2.1, h.2.2⟩
          rw [if_neg hNeg, zero_mul]
      · intro d2 _ hd2
        refine Finset.sum_eq_zero fun c2 _ => by
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hd2]
      · simp
    · intro z2 _ hz2
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun d2 _ => by
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hColL, hz2]
    · simp
  -- Every vertex i has offDiagCompSet (CO(V)) i of card ≤ 2!
  have hV_offZero : ∀ x y : Bus B, x ≠ y →
      (∀ z : Bus B, (z = m0 ∨ z = k₁) →
        (∀ c a, g₁ (c, z) (a, x) = 0) ∨ (∀ c a, g₁ (c, z) (a, y) = 0)) →
      compressedObservable ctx.ω.matrix V x y = 0 := by
    intro x y _ hDisj
    have hBlk : columnBlock V x y = 0 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      change V ((a1, b1), x) ((a2, b2), y) = 0
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z = m0 ∨ z = k₁
      · rcases hDisj z hz with hx0 | hy0
        · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun d2 _ => ?_
          have hIn : (∑ p : Whole (Bus B), star (localLiftA g₁ p ((a1, b1), x)) *
              O_mid p ((c2, d2), z)) = 0 := by
            rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
              Finset.sum_eq_single z]
            · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
              refine Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun d1 _ => by
                simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hx0 c1 a1]
            · intro z1 _ hz1
              rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
              refine Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun d1 _ => by
                rw [hOmid_apply, if_neg (fun h => hz1 h.1), mul_zero]
            · simp
          rw [hIn, zero_mul]
        · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun d2 _ => by
            simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hy0 c2 a2]
      · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun d2 _ => ?_
        have hIn : (∑ p : Whole (Bus B), star (localLiftA g₁ p ((a1, b1), x)) *
            O_mid p ((c2, d2), z)) = 0 := by
          refine Finset.sum_eq_zero fun ⟨⟨c1, d1⟩, z1⟩ _ => ?_
          by_cases h1 : z1 = z
          · subst h1; rw [hOmid_apply, if_neg (fun h => hz h.2.1), mul_zero]
          · rw [hOmid_apply, if_neg (fun h => h1 h.1), mul_zero]
        rw [hIn, zero_mul]
    simp [compressedObservable, hBlk]
  -- Helper: any x ∉ S₁ hits at most ONE wire (unique μ_x), and any x ∈ S₁ has its pair {x, j_x}
  -- hitting ONLY its pair's outputs!
  have hg1r : g₁ * g₁ᴴ = 1 :=
    mul_eq_one_comm.mp (localLiftA_unitary_left g₁ (ctx.hG_unit _ hg₁).1)
  have hRowSat1 : ∀ (r z₀ : Qubit × Bus B),
      g₁ r z₀ * star (g₁ r z₀) = 1 → ∀ z' ≠ z₀, g₁ r z' = 0 := by
    intro r z₀ h1 z' hz'
    have hRowNorm : ∑ w : Qubit × Bus B, g₁ r w * star (g₁ r w) = 1 := by
      have h := congrFun (congrFun hg1r r) r
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), h1] at hRowNorm
    have hRest0 : ∑ w ∈ Finset.univ.erase z₀, (g₁ r w * star (g₁ r w)).re = 0 := by
      have h' : ∑ w ∈ Finset.univ.erase z₀, g₁ r w * star (g₁ r w) = 0 :=
        add_left_cancel (hRowNorm.trans (add_zero 1).symm)
      simpa using congrArg Complex.re h'
    have hnn : ∀ w ∈ Finset.univ.erase z₀, 0 ≤ (g₁ r w * star (g₁ r w)).re := fun w _ => by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add]; nlinarith
    have hTerm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hRest0 z'
      (Finset.mem_erase.mpr ⟨hz', Finset.mem_univ _⟩)
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add] at hTerm
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  -- Therefore every offDiagCompSet of CO(V) has card ≤ 2!
  have hMaxTwo : ∀ i : Bus B, (offDiagCompSet (compressedObservable ctx.ω.matrix V) i).card ≤ 2 := by
    intro i
    by_cases hi : i ∈ S₁
    · obtain ⟨ji, ci, mi0, mi1, φi0, φi1, ψi0, ψi1, _, _, _, hφi0, hφi1, hψi0, hψi1, _,
        hI0, hI1, hJI0, hJI1⟩ := hS₁.2 i hi
      have hPairZero : ∀ a : Bus B, (a = i ∨ a = ji) → ∀ b : Bus B, b ≠ i → b ≠ ji →
          compressedObservable ctx.ω.matrix V a b = 0 ∧
          compressedObservable ctx.ω.matrix V b a = 0 := by
        intro a ha b hbi hbji
        have hab : a ≠ b := by rcases ha with rfl | rfl; exact hbi.symm; exact hbji.symm
        have hDisj : ∀ z : Bus B, (z = m0 ∨ z = k₁) →
            (∀ c q, g₁ (c, z) (q, a) = 0) ∨ (∀ c q, g₁ (c, z) (q, b) = 0) := by
          intro z _
          by_cases hzi : z = mi0 ∨ z = mi1
          · right; intro c q
            rcases hzi with hzi | hzi
            · rw [hzi]
              rcases qubit_eq_or_one_sub ci c with hc | hc
              · rw [hc]; exact hRowSat1 (ci, mi0) (0, i) (by rw [hI0, if_pos ⟨rfl, rfl⟩]; exact hφi0)
                  (q, b) (fun h => hbi (congrArg Prod.snd h))
              · rw [hc]; exact hRowSat1 (1 - ci, mi0) (0, ji) (by rw [hJI0, if_pos ⟨rfl, rfl⟩]; exact hψi0)
                  (q, b) (fun h => hbji (congrArg Prod.snd h))
            · rw [hzi]
              rcases qubit_eq_or_one_sub ci c with hc | hc
              · rw [hc]; exact hRowSat1 (ci, mi1) (1, i) (by rw [hI1, if_pos ⟨rfl, rfl⟩]; exact hφi1)
                  (q, b) (fun h => hbi (congrArg Prod.snd h))
              · rw [hc]; exact hRowSat1 (1 - ci, mi1) (1, ji) (by rw [hJI1, if_pos ⟨rfl, rfl⟩]; exact hψi1)
                  (q, b) (fun h => hbji (congrArg Prod.snd h))
          · left; intro c q
            push_neg at hzi
            rcases ha with rfl | rfl
            · rcases qubit_cases q with rfl | rfl <;> simp [hI0, hI1, hzi.1, hzi.2]
            · rcases qubit_cases q with rfl | rfl <;> simp [hJI0, hJI1, hzi.1, hzi.2]
        exact ⟨hV_offZero a b hab hDisj,
          hV_offZero b a hab.symm (fun z hz => (hDisj z hz).symm)⟩
      have hSub : offDiagCompSet (compressedObservable ctx.ω.matrix V) i ⊆ {i, ji} := by
        intro v hv
        have hR : offDiagReach (compressedObservable ctx.ω.matrix V) i v := (Finset.mem_filter.mp hv).2
        have hClosed : ∀ z : Bus B, offDiagReach (compressedObservable ctx.ω.matrix V) i z →
            z = i ∨ z = ji := by
          intro z hz
          induction hz with
          | refl => exact Or.inl rfl
          | @tail a b _ hab ih =>
            by_contra hNot; push_neg at hNot
            have h0 := hPairZero a ih b hNot.1 hNot.2
            exact hab.2.elim (fun h => h h0.1) (fun h => h h0.2)
        rcases hClosed v hR with rfl | rfl <;> simp
      exact le_trans (Finset.card_le_card hSub) Finset.card_le_two
    · obtain ⟨mi, Ui, _, hUir, hColI⟩ := hS₁.1 i hi
      have hSingleZero : ∀ b : Bus B, b ≠ i →
          compressedObservable ctx.ω.matrix V i b = 0 ∧
          compressedObservable ctx.ω.matrix V b i = 0 := by
        intro b hbi
        have hDisj : ∀ z : Bus B, (z = m0 ∨ z = k₁) →
            (∀ c q, g₁ (c, z) (q, i) = 0) ∨ (∀ c q, g₁ (c, z) (q, b) = 0) := by
          intro z _
          by_cases hzi : z = mi
          · subst hzi; right; intro c q
            have hRowNorm : ∑ w : Qubit × Bus B, g₁ (c, z) w * star (g₁ (c, z) w) = 1 := by
              have h := congrFun (congrFun hg1r (c, z)) (c, z)
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
            have hINorm : ∑ a' : Qubit, g₁ (c, z) (a', i) * star (g₁ (c, z) (a', i)) = 1 := by
              have h := congrFun (congrFun hUir c) c
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hColI] using h
            rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hINorm] at hRowNorm
            have hRest : ∑ y' ∈ Finset.univ.erase i, ∑ a' : Qubit,
                (g₁ (c, z) (a', y') * star (g₁ (c, z) (a', y'))).re = 0 := by
              have h1 : ∑ y' ∈ Finset.univ.erase i, ∑ a' : Qubit,
                  g₁ (c, z) (a', y') * star (g₁ (c, z) (a', y')) = 0 :=
                add_left_cancel (hRowNorm.trans (add_zero 1).symm)
              simpa using congrArg Complex.re h1
            have hnn1 : ∀ y' ∈ Finset.univ.erase i,
                0 ≤ ∑ a' : Qubit, (g₁ (c, z) (a', y') * star (g₁ (c, z) (a', y'))).re := fun y' _ =>
              Finset.sum_nonneg fun a' _ => by
                simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
                  sub_neg_eq_add]; nlinarith
            have hY := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hRest b
              (Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ _⟩)
            have hnn2 : ∀ a' ∈ (Finset.univ : Finset Qubit),
                0 ≤ (g₁ (c, z) (a', b) * star (g₁ (c, z) (a', b))).re := fun a' _ => by
              simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
                sub_neg_eq_add]; nlinarith
            have hA := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hY q (Finset.mem_univ q)
            simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
              sub_neg_eq_add] at hA
            exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
          · left; intro c q; simp [hColI, hzi]
        exact ⟨hV_offZero i b hbi.symm hDisj,
          hV_offZero b i hbi (fun z hz => (hDisj z hz).symm)⟩
      have hSub : offDiagCompSet (compressedObservable ctx.ω.matrix V) i ⊆ {i} := by
        intro v hv
        have hR : offDiagReach (compressedObservable ctx.ω.matrix V) i v := (Finset.mem_filter.mp hv).2
        rcases Relation.ReflTransGen.cases_head hR with rfl | ⟨b, hab, _⟩
        · exact Finset.mem_singleton_self i
        · have h0 := hSingleZero b hab.1.symm
          exact (hab.2.elim (fun h => h h0.1) (fun h => h h0.2)).elim
      exact le_trans (Finset.card_le_card hSub) (by simp)
  -- Now evaluate CO(V) u j = (1/2) * star φ0 * ψ0 * ((U m0)ᴴ * matZ2 * U m0) cu (1 - cu)!
  have hCO_uj : compressedObservable ctx.ω.matrix V u j = 0 := by
    by_contra hNz
    exact r3_3B3_no_terminal_of_maxComp_le_two ctx H hH hDiag hKern c₀ hCard V hV_in
      hju.symm hNz hMaxTwo
  have hEval : compressedObservable ctx.ω.matrix V u j =
      (1 / 2 : ℂ) * (star φ0 * ψ0 * ((U m0)ᴴ * matZ2 * U m0) cu (1 - cu)) := by
    have hV_uj : ∀ a1 b1 a2 b2 : Qubit,
        V ((a1, b1), u) ((a2, b2), j) =
        if a1 = 0 ∧ a2 = 0 ∧ b1 = b2 then
          star φ0 * ψ0 * ((U m0)ᴴ * matZ2 * U m0) cu (1 - cu)
        else 0 := by
      intro a1 b1 a2 b2
      conv_lhs => simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
        Finset.sum_eq_single m0]
      · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
          Finset.sum_eq_single (1 - cu), Finset.sum_eq_single b2]
        · have hIn : (∑ p : Whole (Bus B),
              star (localLiftA g₁ p ((a1, b1), u)) * O_mid p ((1 - cu, b2), m0)) =
              if a1 = 0 ∧ b1 = b2 then
                star φ0 * ((U m0)ᴴ * matZ2 * U m0) cu (1 - cu)
              else 0 := by
            rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm,
              Finset.sum_eq_single m0]
            · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
                Finset.sum_eq_single cu, Finset.sum_eq_single b1]
              · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, hOmid_apply, ↓reduceIte,
                  true_or, true_and]
                rcases qubit_cases a1 with rfl | rfl
                · rw [hU0, if_pos ⟨rfl, rfl⟩]
                  by_cases hbb : b1 = b2
                  · subst hbb; simp
                  · simp [hbb]
                · rw [hU1, if_neg (fun h => hm h.2)]; simp
              · intro d1 _ hd1; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hd1]
              · simp
              · intro c1 _ hc1
                refine Finset.sum_eq_zero fun d1 _ => by
                  rcases qubit_cases a1 with rfl | rfl
                  · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hU0, hc1]
                  · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hU1, hc1]
              · simp
            · intro z1 _ hz1
              rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
              refine Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun d1 _ => by
                rw [hOmid_apply, if_neg (fun h => hz1 h.1), mul_zero]
            · simp
          rw [hIn]
          rcases qubit_cases a2 with rfl | rfl
          · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ0, ↓reduceIte, and_self,
              true_and]
            by_cases h1 : a1 = 0 ∧ b1 = b2
            · rw [if_pos h1, if_pos h1]; ring
            · rw [if_neg h1, if_neg h1, zero_mul]
          · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ1, hm, and_false,
              ↓reduceIte, mul_zero, one_ne_zero, false_and]
        · intro d2 _ hd2; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hd2]
        · simp
        · intro c2 _ hc2
          refine Finset.sum_eq_zero fun d2 _ => by
            rcases qubit_cases a2 with rfl | rfl
            · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ0, hc2]
            · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ1, hc2]
        · simp
      · intro z _ hzm0
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun d2 _ => ?_
        by_cases hzk : z = k₁
        · subst hzk
          rcases qubit_cases a2 with rfl | rfl
          · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ0, hk1_ne_m0]
          · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hJ1, hk1_ne_m1]
        · have hIn0 : (∑ p : Whole (Bus B),
              star (localLiftA g₁ p ((a1, b1), u)) * O_mid p ((c2, d2), z)) = 0 :=
            Finset.sum_eq_zero fun ⟨⟨c1, d1⟩, z1⟩ _ => by
              by_cases h1 : z1 = z
              · subst h1; rw [hOmid_apply, if_neg (fun h => by rcases h.2.1 with rfl | rfl; exact hzm0 rfl; exact hzk rfl), mul_zero]
              · rw [hOmid_apply, if_neg (fun h => h1 h.1), mul_zero]
          rw [hIn0, zero_mul]
      · simp
    conv_lhs =>
      simp only [compressedObservable, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        columnBlock, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single 0]
    · have hIn (b2 : Qubit) :
          (∑ a1 : Qubit, ∑ b1 : Qubit,
            ctx.ω.matrix (0, b2) (a1, b1) * V ((a1, b1), u) ((0, b2), j)) =
          ctx.ω.matrix (0, b2) (0, b2) *
            (star φ0 * ψ0 * ((U m0)ᴴ * matZ2 * U m0) cu (1 - cu)) := by
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single b2]
          · rw [hV_uj 0 b2 0 b2, if_pos ⟨rfl, rfl, rfl⟩]
          · intro b1 _ hb1; rw [hV_uj 0 b1 0 b2, if_neg (fun h => hb1 h.2.2), mul_zero]
          · simp
        · intro a1 _ ha1; refine Finset.sum_eq_zero fun b1 _ => by
            rw [hV_uj a1 b1 0 b2, if_neg (fun h => ha1 h.1), mul_zero]
        · simp
      simp_rw [hIn]
      rw [← Finset.sum_mul]
      have hHalf : (∑ b2 : Qubit, ctx.ω.matrix (0, b2) (0, b2)) = (1 / 2 : ℂ) :=
        diagBlockA0_trace_eq_half ctx.ω.matrix ctx.ω.trace_one hEqA
      rw [hHalf]
    · intro a2 _ ha2
      refine Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ => by
        rw [hV_uj a1 b1 a2 b2, if_neg (fun h => ha2 h.2.1), mul_zero]
    · simp
  rw [hEval] at hCO_uj
  have h1 : star φ0 * ψ0 * ((U m0)ᴴ * matZ2 * U m0) cu (1 - cu) = 0 :=
    (mul_eq_zero.mp hCO_uj).resolve_left (by norm_num)
  have hOff : ((U m0)ᴴ * matZ2 * U m0) cu (1 - cu) = 0 :=
    (mul_eq_zero.mp h1).resolve_left
      (mul_ne_zero (star_ne_zero.mpr (unit_mul_ne_zero hφ0)) (unit_mul_ne_zero hψ0))
  exact isZNorm2_of_conj_matZ2_offdiag_zero (U m0) (hU m0).1 (hU m0).2 cu hOff

/-- **Localized `Z_B ⊗ (Q_{n0} + Q_{n1})` Non-Partner Monomiality (`siteB` Mirror via `ctx.swap`):** -/
theorem b2r3_3b3_nonPartner_monomial_B [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (h₁ : SiteGate B) (hh₁ : localLiftB h₁ ∈ ctx.G) (S₁ : Set (Bus B)) (hS₁ : IsR3SplitOrLocal h₁ S₁)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hju : j ≠ u) (hm : m0 ≠ m1)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hU0 : ∀ b k, h₁ (b, k) (0, u) = if b = cu ∧ k = m0 then φ0 else 0)
    (hU1 : ∀ b k, h₁ (b, k) (1, u) = if b = cu ∧ k = m1 then φ1 else 0)
    (hJ0 : ∀ b k, h₁ (b, k) (0, j) = if b = 1 - cu ∧ k = m0 then ψ0 else 0)
    (hJ1 : ∀ b k, h₁ (b, k) (1, j) = if b = 1 - cu ∧ k = m1 then ψ1 else 0)
    (h₂ : SiteGate B) (hh₂ : localLiftB h₂ ∈ ctx.G)
    (n0 n1 p0 p1 : Bus B) (c₂ : Qubit) (a0 a1 b0 b1 : ℂ)
    (hn : n0 ≠ n1)
    (ha0 : a0 * star a0 = 1) (ha1 : a1 * star a1 = 1) (hb0 : b0 * star b0 = 1) (hb1 : b1 * star b1 = 1)
    (hH2_0 : h₂ (c₂, p0) (0, n0) = a0) (hH2_1 : h₂ (c₂, p1) (1, n0) = a1)
    (hH2_2 : h₂ (1 - c₂, p0) (0, n1) = b0) (hH2_3 : h₂ (1 - c₂, p1) (1, n1) = b1)
    (lB : SiteGate B) (hlB : localLiftB lB ∈ ctx.G)
    (σ : Bus B → Bus B) (V : Bus B → QMat)
    (hσ : Function.Injective σ)
    (hV : ∀ x, (V x)ᴴ * V x = 1 ∧ V x * (V x)ᴴ = 1)
    (hColL : ∀ x b k a, lB (b, k) (a, x) = if k = σ x then V x b a else 0)
    (hMap0 : σ m0 = n0) (hNotPartner : σ m1 ≠ n1) :
    IsZNorm2 (V m0) := by
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hSwLift : ∀ (g : SiteGate B), localLiftB g ∈ ctx.G → localLiftA g ∈ ctx.swap.G := by
    intro g hg
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA g) = localLiftB g := by
      ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩; simp [swapWholeMatrix, swapWholeEquiv]
    rw [hEq]; exact hg
  have hEqASwap : ∀ b d : Qubit,
      ctx.swap.ω.matrix (0, b) (0, d) = ctx.swap.ω.matrix (1, b) (1, d) :=
    fun b d => by simpa [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] using hEqB b d
  exact b2r3_3b3_nonPartner_monomial ctx.swap H hH hDiag hKernSwap c₀ hCard hEqASwap
    h₁ (hSwLift h₁ hh₁) S₁ hS₁ u j m0 m1 cu φ0 φ1 ψ0 ψ1 hju hm hφ0 hφ1 hψ0 hψ1 hU0 hU1 hJ0 hJ1
    h₂ (hSwLift h₂ hh₂) n0 n1 p0 p1 c₂ a0 a1 b0 b1 hn ha0 ha1 hb0 hb1 hH2_0 hH2_1 hH2_2 hH2_3
    lB (hSwLift lB hlB) σ V hσ hV hColL hMap0 hNotPartner

/-! ### Section 6: Honest Upgraded Cell-1 Return (`b2r3_3b3_cell1_decoupled_red`) & 2-Cell Wiring -/

/-- **Upgraded Honest Reduced Cell-1 Return (`3B3_C1_RANK_GE3_V2`, Strict Upgrade Over `#239`):**
Matches the exact `hC1` callback signature of frozen `b2r3_3b3_rank_2cell_partition`,
unconditionally discharging EVERY word admitting a decoupled per-site monomial gauge
`IsDecoupledMonomialGauge w` (strictly enlarging `#239`'s coupled `IsConsistentMonomialGauge w`
to close ALL `C-H` counterexample words, ALL pure-`siteA` + `siteB`-local words, ALL
pure-`siteB` + `siteA`-local words, and all decoupled-gauge words!) while exposing ONLY the
strictly smaller remaining callback `¬ IsDecoupledMonomialGauge w` together with unconditionally
proved `K_A ≠ 0` and `K_B ≠ 0`. -/
theorem b2r3_3b3_cell1_decoupled_red [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (_hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (_hρ : ρ.PosSemidef)
    (_hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (_hCardB : 3 ≤ Fintype.card B)
    (_hDetA : (diagBlockA0 ctx.ω.matrix).det ≠ 0)
    (_hDetB : (diagBlockB0 ctx.ω.matrix).det ≠ 0)
    (_hNotAbs : ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
      (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)))
    (_p : List (LocalLetter B)) (_ℓ : LocalLetter B) (_suf : List (LocalLetter B))
    (_hw : w = _p ++ _ℓ :: _suf) (_hPairP : Is3B3PairWord ctx _p)
    (_hNotNext : ¬ Is3B3PairWord ctx (_p ++ [_ℓ]))
    (_c : GraphComp H hH) (_k : Bus B)
    (_hFailA : HasFailedTerminalACutMinor ctx.T (compOf H hH) _c _k)
    (_hFailB : HasFailedTerminalBCutMinor ctx.T (compOf H hH) _c _k)
    (_hCell1 : Cell3B3_RankGe3_V2 ctx)
    (hNonDecoupled : ¬ IsDecoupledMonomialGauge w →
      (∃ b d : Qubit, ctx.ω.matrix (0, b) (1, d) ≠ 0) →
      (∃ a c : Qubit, ctx.ω.matrix (a, 0) (c, 1) ≠ 0) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  by_cases hG : IsDecoupledMonomialGauge w
  · exact (b2r3_3b3_decoupled_gauge_false ctx H hDiag hNe hKern w hLeg.1 hTerm hG).elim
  · exact hNonDecoupled hG (b2r3_3b3_offDiagBlockA_ne_zero ctx hEqA)
      (b2r3_3b3_offDiagBlockB_ne_zero ctx hEqB)

/-- **Upgraded Honest 2-Cell Partition Return (`b2r3_3b3_2cell_decoupled_red`):**
Wires `b2r3_3b3_cell1_decoupled_red` directly into frozen `b2r3_3b3_rank_2cell_partition`
(matching the exact registered consumer `r3_3B3_saturatedOrbit_terminal_coverage_not_gie` at
threshold `1/100 + 1/1000 = 11/1000`), leaving ONLY:
1. the strictly smaller Cell-1 residual `¬ IsDecoupledMonomialGauge w` (with `K_A ≠ 0, K_B ≠ 0`), and
2. Cell 2 (`Cell3B3_RankLe2_V2 ctx`). -/
theorem b2r3_3b3_2cell_decoupled_red [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hC1_NonDec : 3 ≤ Fintype.card B →
      (diagBlockA0 ctx.ω.matrix).det ≠ 0 →
      (diagBlockB0 ctx.ω.matrix).det ≠ 0 →
      ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
        (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)) →
      ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
        w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
        ∀ (c : GraphComp H hH) (k : Qubit × B),
          HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
          HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
          Cell3B3_RankGe3_V2 ctx →
          ¬ IsDecoupledMonomialGauge w →
          (∃ b d : Qubit, ctx.ω.matrix (0, b) (1, d) ≠ 0) →
          (∃ a c : Qubit, ctx.ω.matrix (a, 0) (c, 1) ≠ 0) →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : 3 ≤ Fintype.card B →
      ¬ (HasAllOccupiedBasisPPT3B3 ctx ρ ∧
        (HasTerminalZeroPhaseEdge3B3 ctx H ∨ (H * ρ).trace = 0)) →
      ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
        w = p ++ ℓ :: suf → Is3B3PairWord ctx p → ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
        ∀ (c : GraphComp H hH) (k : Qubit × B),
          HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
          HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
          Cell3B3_RankLe2_V2 ctx →
          ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exact b2r3_3b3_rank_2cell_partition m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB w hLeg hTerm
    ρ hρ hNative
    (fun hCardB hDetA hDetB hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hCell1 =>
      b2r3_3b3_cell1_decoupled_red m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB w hLeg hTerm
        ρ hρ hNative hCardB hDetA hDetB hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hCell1
        (hC1_NonDec hCardB hDetA hDetB hNotAbs p ℓ suf hw hPairP hNotNext c k hFailA hFailB hCell1))
    hC2

end B2R33B3RankGe3Finish

end SixBirdsQGGR.Verdict
