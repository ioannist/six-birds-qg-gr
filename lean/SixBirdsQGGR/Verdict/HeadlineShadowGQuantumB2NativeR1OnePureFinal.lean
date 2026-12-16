import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureComplete
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusFinish

/-! A clock support sum needs to cover only the label being read. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureFinal

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeR1MixedComplete
open HeadlineShadowGQuantumB2NativeR1MixedTwoBusFinish
open HeadlineShadowGQuantumB2NativeR1OnePureComplete HeadlineShadowGQuantumB2NativeR12ActiveClose

open private clock_covariance_of_two_returns columns from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureComplete
open private labelProjection commute_labelProjection_tensor terminal_pullback_commutes_order
  clock_commutes_label_projection order_sign_ne from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose
open private comparisonReflection_hermitian diagonal_commute_entry sharedTemporalOp_entry matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private labelMatrix labelMatrix_mul labelMatrix_adjoint from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

open private matterBlock_mul_input_diagonal compressedEffect_eq_block_trace from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev Probe (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev QMat := CMatrix Qubit Qubit
private abbrev ray (u : Qubit → ℂ) : QMat := Matrix.vecMulVec u (star u)

private theorem clock_commutator_annihilates_support {ι : Type} [Fintype ι] [DecidableEq ι]
    (J E Ω D : CMatrix ι ι) (a : ℂ)
    (hD : D * Dᴴ = 1) (hDE : Commute D E) (hΩE : Commute Ω E)
    (hJE : Commute (J * Ω) E) (hCov : Dᴴ * J * D = a • J) :
    (J * E - E * J) * (Ω + D * Ω * Dᴴ) = 0 := by
  let C := J * E - E * J
  have hC : C * Ω = 0 := by
    change (J * E - E * J) * Ω = 0
    rw [Matrix.sub_mul, Matrix.mul_assoc, ← hΩE.eq, ← Matrix.mul_assoc J Ω E,
      hJE.eq, Matrix.mul_assoc, sub_self]
  have hJD : J * D = a • (D * J) := by
    calc
      _ = (D * Dᴴ) * J * D := by rw [hD, Matrix.one_mul]
      _ = D * (Dᴴ * J * D) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hCov, Matrix.mul_smul]
  have hCD : C * D = a • (D * C) := by
    change (J * E - E * J) * D = a • (D * (J * E - E * J))
    rw [Matrix.sub_mul, Matrix.mul_assoc J E D, ← hDE.eq, ← Matrix.mul_assoc J D E,
      Matrix.mul_assoc E J D, hJD, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      Matrix.mul_assoc D J E, ← Matrix.mul_assoc E D J, ← hDE.eq, Matrix.mul_assoc D E J,
      ← Matrix.mul_sub]
  change C * (Ω + D * Ω * Dᴴ) = 0
  rw [Matrix.mul_add, hC, zero_add, ← Matrix.mul_assoc C (D * Ω) Dᴴ,
    ← Matrix.mul_assoc C D Ω, hCD, Matrix.smul_mul, Matrix.mul_assoc D C Ω,
    hC, Matrix.mul_zero, smul_zero, Matrix.zero_mul]

/-- The right inverse may be supported on the single projection being tested. -/
private theorem commute_of_preparations_at_projection {ι : Type} [Fintype ι] [DecidableEq ι]
    (J E Ω D R : CMatrix ι ι) (a : ℂ)
    (hJ : J.IsHermitian) (hE : E.IsHermitian) (hEE : E * E = E)
    (hD : D * Dᴴ = 1) (hDE : Commute D E) (hΩE : Commute Ω E)
    (hJE : Commute (J * Ω) E) (hCov : Dᴴ * J * D = a • J)
    (hCover : (Ω + D * Ω * Dᴴ) * R = E) : Commute J E := by
  let C := J * E - E * J
  have hSum : C * (Ω + D * Ω * Dᴴ) = 0 :=
    clock_commutator_annihilates_support J E Ω D a hD hDE hΩE hJE hCov
  have hRight : C * E = 0 := by
    rw [← hCover, ← Matrix.mul_assoc, hSum, Matrix.zero_mul]
  have hStar : Cᴴ = -C := by
    simp only [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hE.eq, hJ.eq, neg_sub]
  have hLeft : E * C = 0 := by
    have h := congrArg Matrix.conjTranspose hRight
    rw [Matrix.conjTranspose_mul, hStar, hE.eq, Matrix.mul_neg, Matrix.conjTranspose_zero,
      neg_eq_zero] at h
    exact h
  have hRecover : C * E + E * C = C := by
    change (J * E - E * J) * E + E * (J * E - E * J) = J * E - E * J
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc J E E, ← Matrix.mul_assoc E E J,
      hEE, Matrix.mul_assoc E J E]
    abel
  change J * E = E * J
  apply sub_eq_zero.mp
  change C = 0
  rw [← hRecover, hRight, hLeft, zero_add]

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [Nonempty B] in
private theorem labelProjection_eq_labelMatrix (k : Label B) :
    labelProjection k = labelMatrix (Equiv.refl (Label B)) (fun i => if i = k then 1 else 0) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hi : i = k <;> by_cases hj : j = k <;> by_cases h : i = j <;>
    simp_all [labelProjection, labelMatrix, Matrix.kroneckerMap_apply, eq_comm]

private theorem support_sum_right_inverse_at_label (ctx : QuantumContext B) (k : Label B)
    (hBlock : let L := ctx.LA k.1 ⊗ₖ ctx.LB k.1
      IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ)) :
    let Ω := ctx.ω.matrix ⊗ₖ (1 : Probe B)
    let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
    ∃ R : Gate B, (Ω + D * Ω * Dᴴ) * R = labelProjection k := by
  let Ω := ctx.ω.matrix ⊗ₖ (1 : Probe B)
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let L (i : Label B) : Matter := ctx.LA i.1 ⊗ₖ ctx.LB i.1
  let M (i : Label B) : Matter := ctx.ω.matrix + L i * ctx.ω.matrix * (L i)ᴴ
  have hD : D = labelMatrix (Equiv.refl (Label B)) L := by
    ext ⟨p,i⟩ ⟨q,j⟩
    rw [show D (p,i) (q,j) = _ from sharedTemporalOp_entry ctx p q i j]
    change (if i = j then L i p q else 0) = if i = j then L j p q else 0
    split
    · congr
    · rfl
  have hΩ : Ω = labelMatrix (Equiv.refl (Label B)) (fun _ => ctx.ω.matrix) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h : i = j <;> simp [Ω, labelMatrix, Matrix.kroneckerMap_apply, h]
  have hSum : Ω + D * Ω * Dᴴ = labelMatrix (Equiv.refl (Label B)) M := by
    rw [hD, hΩ, labelMatrix_adjoint, labelMatrix_mul, labelMatrix_mul]
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h : i = j <;> simp [labelMatrix, M, h, Matrix.add_apply]
  let v : Units Matter := (show IsUnit (M k) from hBlock).unit
  let R (i : Label B) : Matter := if i = k then ↑v⁻¹ else 0
  change ∃ W : Gate B, (Ω + D * Ω * Dᴴ) * W = labelProjection k
  refine ⟨labelMatrix (Equiv.refl (Label B)) R, ?_⟩
  rw [hSum, labelMatrix_mul, labelProjection_eq_labelMatrix]
  congr 1
  funext i
  by_cases hi : i = k
  · subst i
    simpa only [R, if_pos rfl, ← (show IsUnit (M k) from hBlock).unit_spec] using Units.mul_inv v
  · simp [R, hi]

/-- The reached reflection commutes with the projector of each covered
label, even when the actual clock support sum is singular elsewhere. -/
theorem ctx_reached_reflection_commutes_at_covered_label (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Probe B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (a : ℂ) (hCov : let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
      Dᴴ * reachedOrderReflection ctx * D = a • reachedOrderReflection ctx)
    (k : Label B) (hBlock : let L := ctx.LA k.1 ⊗ₖ ctx.LB k.1
      IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ)) :
    Commute (reachedOrderReflection ctx) (labelProjection k) := by
  let Ω := ctx.ω.matrix ⊗ₖ (1 : Probe B)
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let J := reachedOrderReflection ctx
  let E := labelProjection k
  obtain ⟨R,hR⟩ := support_sum_right_inverse_at_label ctx k hBlock
  have hE : E.IsHermitian := by
    change ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))ᴴ =
      (1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)
    simp [Matrix.conjTranspose_kronecker]
  have hEE : E * E = E := by
    change labelProjection k * labelProjection k = labelProjection k
    rw [labelProjection_eq_labelMatrix, labelMatrix_mul]
    congr 1
    funext i
    by_cases h : i = k <;> simp [h]
  have hΩ : Commute Ω E := by
    simpa only [Ω, Matrix.diagonal_one] using
      commute_labelProjection_tensor ctx.ω.matrix (fun _ => (1 : ℂ)) k
  have hJΩ : Commute (J * Ω) E := by
    change Commute (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Probe B))) _
    rw [hCompare]
    exact commute_labelProjection_tensor _ _ k
  exact commute_of_preparations_at_projection J E Ω D R a (comparisonReflection_hermitian ctx)
    hE hEE (ctx.hG_unit _ ctx.hD_mem).2 (clock_commutes_label_projection ctx k) hΩ hJΩ hCov hR

/-- Paired normalization eliminates cross-order population entries at
any single covered output label. -/
theorem ctx_cross_population_zero_at_covered_label (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Probe B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSquare : NormalizesPhysicalOrder (ctx.T * ctx.T))
    (hClock : NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T))
    (k : Label B) (hBlock : let L := ctx.LA k.1 ⊗ₖ ctx.LB k.1
      IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ))
    (i j : Label B) (hij : i.1 ≠ j.1) : compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  obtain ⟨s,hs,hS⟩ := hSquare
  obtain ⟨t,_,hC⟩ := hClock
  let Z : Gate B := outputOrderSign Prod.fst
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let E := labelProjection k
  have hU := ctx.hG_unit _ ctx.hT_mem
  have hCov : Dᴴ * reachedOrderReflection ctx * D = (t / s) • reachedOrderReflection ctx :=
    clock_covariance_of_two_returns ctx.T D Z hU.2 s t hs hS hC
  have hE := ctx_reached_reflection_commutes_at_covered_label ctx K f hCompare _ hCov k hBlock
  have hPull : Commute Z (ctx.Tᴴ * E * ctx.T) :=
    terminal_pullback_commutes_order ctx.T 1 Z E hU (by simp) hE
      (Commute.one_left _) s hs (by simpa only [Matrix.mul_one] using hS)
  have hZero (p q : Path) : (ctx.Tᴴ * E * ctx.T) (q,i) (p,j) = 0 := by
    by_contra hn
    exact order_sign_ne hij
      (diagonal_commute_entry (show Commute (Matrix.diagonal _) _ from hPull) hn)
  change (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
    (ctx.Tᴴ * E * ctx.T) (q,i) (p,j)) = 0
  simp only [hZero, mul_zero, Finset.sum_const_zero]

/-- The non-collinearity test is exactly the unit test for the two-column frame. -/
private theorem frame_unit_of_not_scalar (u v : Qubit → ℂ) (hu : u ≠ 0)
    (hv : ∀ z : ℂ, v ≠ z • u) : IsUnit (columns u v) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  rw [Matrix.det_fin_two] at hd
  change u 0 * v 1 - v 0 * u 1 = 0 at hd
  have h := sub_eq_zero.mp hd
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      funext i
      fin_cases i
      · exact h0
      · exact h1
    have hv0 : v 0 = 0 := by
      rw [h0, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_right h1
    apply hv (v 1 / u 1)
    funext i
    fin_cases i
    · simp [hv0, h0]
    · exact (div_mul_cancel₀ _ h1).symm
  · apply hv (v 0 / u 0)
    funext i
    fin_cases i
    · exact (div_mul_cancel₀ _ h0).symm
    · change v 1 = (v 0 / u 0) * u 1
      rw [div_mul_eq_mul_div, eq_div_iff h0, mul_comm (v 1)]
      exact h

private theorem guard_gives_moving_frame (L : Qubit → QMat) (u : Qubit → ℂ)
    (hL : ∀ c, (L c)ᴴ * L c = 1)
    (hGuard : ¬ ∃ z : ℂ, L 0 *ᵥ u = z • (L 1 *ᵥ u))
    (a b : Qubit) (hab : a ≠ b) (hFixed : ∃ z : ℂ, L a *ᵥ u = z • u) :
    IsUnit (columns u (L b *ᵥ u)) := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hGuard ⟨0, by simp⟩
  have hLu (c : Qubit) : L c *ᵥ u ≠ 0 := by
    intro h
    apply hu
    have he := congrArg (fun v => (L c)ᴴ *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec, hL c, Matrix.one_mulVec, Matrix.mulVec_zero] using he
  obtain ⟨s,hs⟩ := hFixed
  apply frame_unit_of_not_scalar u _ hu
  intro t ht
  have hst (x y : ℂ) (hx : x ≠ 0) : y • u = (y / x) • (x • u) := by
    rw [smul_smul, div_mul_cancel₀ _ hx]
  have hs₀ : s ≠ 0 := by
    intro hz
    exact hLu a (by simpa [hz] using hs)
  have ht₀ : t ≠ 0 := by
    intro hz
    exact hLu b (by simpa [hz] using ht)
  fin_cases a <;> fin_cases b
  · exact hab rfl
  · change L 0 *ᵥ u = s • u at hs
    change L 1 *ᵥ u = t • u at ht
    exact hGuard ⟨s / t, by rw [hs, ht]; exact hst t s ht₀⟩
  · change L 1 *ᵥ u = s • u at hs
    change L 0 *ᵥ u = t • u at ht
    exact hGuard ⟨t / s, by rw [hs, ht]; exact hst s t hs₀⟩
  · exact hab rfl

/-- A fixed pure ray on one clock order forces faithful preparation coverage
on the other clock order, for a pure Site-A factor and faithful Site-B factor. -/
theorem ctx_onePureA_moving_order_support (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef) (hτunit : IsUnit τ)
    (hω : ctx.ω.matrix = ray u ⊗ₖ τ)
    (a b : Qubit) (hab : a ≠ b) (hFixed : ∃ z : ℂ, ctx.LA a *ᵥ u = z • u) :
    let L := ctx.LA b ⊗ₖ ctx.LB b
    IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ) := by
  have hGuard : ¬ ∃ z : ℂ, ctx.LA 0 *ᵥ u = z • (ctx.LA 1 *ᵥ u) := by
    intro h
    let F (i : Qubit) := if i = 0 then τ else 0
    refine ctx.hTO_not_same_ray_A (fun _ => u) F (fun i => ?_) ?_ (fun _ => h)
    · fin_cases i <;> simp [F, hτ, Matrix.PosSemidef.zero]
    · rw [hω, Fin.sum_univ_two]
      simp [F]
  have hFrame := guard_gives_moving_frame ctx.LA u (fun c => (ctx.hLA_unit c).1)
    hGuard a b hab hFixed
  dsimp only
  rw [hω]
  exact onePure_clock_matter_support_sum_isUnit u τ (ctx.LA b) (ctx.LB b) hτunit
    (isUnit_iff_exists_inv.mpr ⟨_, (ctx.hLB_unit b).2⟩) hFrame

/-- The same moving-order support consequence for a pure Site-B factor. -/
theorem ctx_onePureB_moving_order_support (ctx : QuantumContext B)
    (τ : QMat) (u : Qubit → ℂ) (hτ : τ.PosSemidef) (hτunit : IsUnit τ)
    (hω : ctx.ω.matrix = τ ⊗ₖ ray u)
    (a b : Qubit) (hab : a ≠ b) (hFixed : ∃ z : ℂ, ctx.LB a *ᵥ u = z • u) :
    let L := ctx.LA b ⊗ₖ ctx.LB b
    IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ) := by
  have hGuard : ¬ ∃ z : ℂ, ctx.LB 0 *ᵥ u = z • (ctx.LB 1 *ᵥ u) := by
    intro h
    let F (i : Qubit) := if i = 0 then τ else 0
    refine ctx.hTO_not_same_ray_B F (fun _ => u) (fun i => ?_) ?_ (fun _ => h)
    · fin_cases i <;> simp [F, hτ, Matrix.PosSemidef.zero]
    · rw [hω, Fin.sum_univ_two]
      simp [F]
  have hFrame := guard_gives_moving_frame ctx.LB u (fun c => (ctx.hLB_unit c).1)
    hGuard a b hab hFixed
  dsimp only
  rw [hω]
  exact onePure_clock_matter_support_sum_isUnit_swap u τ (ctx.LB b) (ctx.LA b) hτunit
    (isUnit_iff_exists_inv.mpr ⟨_, (ctx.hLA_unit b).2⟩) hFrame

/-- One cross-order phase entry pins the common phase direction. A covered
terminal population coordinate then vanishes on every zero-diagonal probe. -/
theorem ctx_strict_population_diagonal_at_covered_label (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Probe B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSquare : NormalizesPhysicalOrder (ctx.T * ctx.T))
    (hClock : NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T))
    (H : Probe B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i.1 ≠ j.1) (hEdge : H i j ≠ 0)
    (k : Label B) (hBlock : let L := ctx.LA k.1 ⊗ₖ ctx.LB k.1
      IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ))
    (X : Probe B) (hX : X ∈ zeroDiagonal (Label B)) :
    populationReadout ctx ctx.T X k = 0 := by
  obtain ⟨v,hv⟩ := strictB2_family_factors_through_phase ctx
    (fun _ : Unit => ctx.T) (fun _ => ctx.hT_mem) H hDiag hNe hKer
  have read (Y : Probe B) (hY : Y ∈ zeroDiagonal (Label B)) :
      populationReadout ctx ctx.T Y k = (H * Y).trace * (v ()).2 k := by
    exact congrArg (fun r : Unit → Matter × (Label B → ℂ) => (r ()).2 k) (hv Y hY)
  have hP : matUnit j i ∈ zeroDiagonal (Label B) := by
    intro x
    have hji : j ≠ i := fun e => hij (congrArg Prod.fst e.symm)
    by_cases h : x = j
    · subst x
      simp [matUnit, hji]
    · simp [matUnit, h]
  have hZero := ctx_cross_population_zero_at_covered_label ctx K f hCompare hSquare hClock
    k hBlock i j hij
  have hPi := read (matUnit j i) hP
  change (compressedEffect ctx.ω.matrix ctx.T k * matUnit j i).trace = _ at hPi
  rw [trace_mul_matUnit, trace_mul_matUnit, hZero] at hPi
  rw [read X hX, (mul_eq_zero.mp hPi.symm).resolve_left hEdge, mul_zero]

/-- The terminal need only carry the prepared support into the two-preparation
range. This gives every cross-order zero even if the preparation sum is singular. -/
theorem ctx_cross_population_zero_of_prepared_terminal_support (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Probe B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSquare : NormalizesPhysicalOrder (ctx.T * ctx.T))
    (hClock : NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T))
    (hCover : let Ω := ctx.ω.matrix ⊗ₖ (1 : Probe B)
      let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
      ∃ V : Gate B, (Ω + D * Ω * Dᴴ) * V = ctx.T * Ω)
    (i j : Label B) (hij : i.1 ≠ j.1) (k : Label B) :
    compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  obtain ⟨s,hs,hS⟩ := hSquare
  obtain ⟨t,_,hC⟩ := hClock
  obtain ⟨V,hV⟩ := hCover
  let Z : Gate B := outputOrderSign Prod.fst
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let Ω := ctx.ω.matrix ⊗ₖ (1 : Probe B)
  let J := reachedOrderReflection ctx
  let E := labelProjection k
  let Q := ctx.Tᴴ * E * ctx.T
  let C := J * E - E * J
  have hU := (ctx.hG_unit _ ctx.hT_mem).2
  have hCov : Dᴴ * J * D = (t / s) • J :=
    clock_covariance_of_two_returns ctx.T D Z hU s t hs hS hC
  have hΩ : Commute Ω E := by
    simpa only [Ω, Matrix.diagonal_one] using
      commute_labelProjection_tensor ctx.ω.matrix (fun _ => (1 : ℂ)) k
  have hJΩ : Commute (J * Ω) E := by
    change Commute (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Probe B))) _
    rw [hCompare]
    exact commute_labelProjection_tensor _ _ k
  have hNull : C * (Ω + D * Ω * Dᴴ) = 0 :=
    clock_commutator_annihilates_support J E Ω D _ (ctx.hG_unit _ ctx.hD_mem).2
      (clock_commutes_label_projection ctx k) hΩ hJΩ hCov
  have hTerminalNull : C * (ctx.T * Ω) = 0 := by
    rw [← hV, ← Matrix.mul_assoc, hNull, Matrix.zero_mul]
  have hPullJ : ctx.Tᴴ * J * ctx.T = s • Z := by
    simpa only [J, reachedOrderReflection, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hS
  have hMul (A F : Gate B) : ctx.Tᴴ * (A * F) * ctx.T =
      (ctx.Tᴴ * A * ctx.T) * (ctx.Tᴴ * F * ctx.T) := by
    symm
    calc
      _ = ctx.Tᴴ * A * (ctx.T * ctx.Tᴴ) * F * ctx.T := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hU, Matrix.mul_one, Matrix.mul_assoc]
  have hPullC : ctx.Tᴴ * C * ctx.T = s • (Z * Q - Q * Z) := by
    dsimp only [C]
    rw [Matrix.mul_sub, Matrix.sub_mul, hMul, hMul, hPullJ, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_sub]
  have hZero : (Z * Q - Q * Z) * Ω = 0 := by
    have h := calc
      (ctx.Tᴴ * C * ctx.T) * Ω = ctx.Tᴴ * (C * (ctx.T * Ω)) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hTerminalNull, Matrix.mul_zero]
    rw [hPullC, Matrix.smul_mul] at h
    exact (smul_eq_zero.mp h).resolve_left hs
  have hZΩ : Commute Z Ω := by
    change Z * Ω = Ω * Z
    dsimp only [Z, outputOrderSign]
    ext ⟨p,x⟩ ⟨q,y⟩
    by_cases h : x = y
    · subst y
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    · simp [Ω, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply, h]
  have hZQΩ : Commute Z (Q * Ω) := by
    change Z * (Q * Ω) = (Q * Ω) * Z
    rw [Matrix.sub_mul, Matrix.mul_assoc Z Q Ω, Matrix.mul_assoc Q Z Ω, hZΩ.eq,
      ← Matrix.mul_assoc Q Ω Z] at hZero
    exact sub_eq_zero.mp hZero
  have hBlock : matterBlock (Q * Ω) i j = 0 := by
    ext p q
    change (Q * Ω) (p,i) (q,j) = 0
    by_contra hn
    exact order_sign_ne hij
      (diagonal_commute_entry (show Commute (Matrix.diagonal _) _ from hZQΩ) hn)
  rw [compressedEffect_eq_block_trace]
  have hBlock' : matterBlock Q i j * ctx.ω.matrix = 0 := by
    simpa only [Ω, ← Matrix.diagonal_one, matterBlock_mul_input_diagonal, one_smul] using hBlock
  rw [show matterBlock (ctx.Tᴴ * (1 ⊗ₖ Matrix.single k k 1) * ctx.T) i j =
    matterBlock Q i j from rfl, hBlock', Matrix.trace_zero]

/-- The literal two-bus shadow requires a cross-order phase. Paired
normalization and terminal preparation coverage exclude that shadow. -/
theorem quantum_model_two_bus_prepared_terminal_support_not_shadowG
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hSource : ctx.ω = m.point.matter)
    (hTerminal : ctx.T = reindexedCircuit m e m.core.word)
    (hSquare : NormalizesPhysicalOrder (ctx.T * ctx.T))
    (hClock : NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T))
    (hCover : let Ω := ctx.ω.matrix ⊗ₖ (1 : Probe (Fin 2))
      let D : Gate (Fin 2) := sharedTemporalOp ctx.LA ctx.LB
      ∃ V : Gate (Fin 2), (Ω + D * Ω * Dᴴ) * V = ctx.T * Ω)
    (H : Probe (Fin 2)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) : ¬ ShadowGPredicate m := by
  intro hShadow
  obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg
      e hOrder ctx hSource hTerminal
  obtain ⟨i,j,hEdge⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    exact hNe (Matrix.ext h)
  have hij := quantum_model_strict_two_bus_only_cross_order_edges kappa m hBase hShadow hBg
    e hOrder ctx hSource hTerminal H hDiag hNe hKer i j hEdge
  have hDiagP : ∀ k, matUnit j i k k = 0 := by
    intro k
    have hji : j ≠ i := fun e => hij (congrArg Prod.fst e.symm)
    by_cases h : k = j
    · subst k
      simp [matUnit, hji]
    · simp [matUnit, h]
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
    constructor
    · intro k
      rw [trace_mul_matUnit]
      exact ctx_cross_population_zero_of_prepared_terminal_support ctx K f hCompare
        hSquare hClock hCover i j hij k
    · intro c
      rw [trace_orderProj_mul]
      exact Finset.sum_eq_zero fun b _ => hDiagP (c,b)
  exact hEdge (by simpa only [trace_mul_matUnit] using ((hKer _).mp hX).2)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureFinal
