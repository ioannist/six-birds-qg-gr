import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureFinish
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose

/-! The two signed order returns can transport the weighted comparison to
a second preparation. Their sum recovers a faithful cancellation law. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureComplete

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedClose HeadlineShadowGQuantumB2NativeR12ActiveClose

open private labelProjection commute_labelProjection_tensor terminal_pullback_commutes_order
  clock_commutes_label_projection order_sign_ne from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose
open private diagonal_commute_entry sharedTemporalOp_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private unitPopulation_zero_power_eq_effect from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private labelMatrix labelMatrix_mul labelMatrix_adjoint labelMatrix_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The signed unitary action transports the physical order reflection
to a nonzero scalar multiple of itself. -/
def NormalizesPhysicalOrder (W : Gate B) : Prop :=
  ∃ s : ℂ, s ≠ 0 ∧ Wᴴ * outputOrderSign Prod.fst * W = s • outputOrderSign Prod.fst

omit [Nonempty B] in
/-- Two normalizing composites make the reached reflection covariant
under the actual middle unitary. -/
private theorem clock_covariance_of_two_returns (T D Z : Gate B)
    (hT : T * Tᴴ = 1) (s t : ℂ) (hs : s ≠ 0)
    (hSquare : (T * T)ᴴ * Z * (T * T) = s • Z)
    (hClock : (T * D * T)ᴴ * Z * (T * D * T) = t • Z) :
    Dᴴ * (Tᴴ * Z * T) * D = (t / s) • (Tᴴ * Z * T) := by
  let J := Tᴴ * Z * T
  have cancel (W : Gate B) : T * (Tᴴ * W * T) * Tᴴ = W := by
    calc
      _ = (T * Tᴴ) * W * (T * Tᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT, Matrix.one_mul, Matrix.mul_one]
  have pull (W : Gate B) (a : ℂ) (h : Tᴴ * W * T = a • Z) :
      W = a • (T * Z * Tᴴ) := by
    calc
      _ = T * (Tᴴ * W * T) * Tᴴ := (cancel W).symm
      _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]
  have hS : J = s • (T * Z * Tᴴ) := pull J s (by
    simpa only [J, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hSquare)
  have hD : Dᴴ * J * D = t • (T * Z * Tᴴ) := pull _ t (by
    simpa only [J, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hClock)
  change Dᴴ * J * D = (t / s) • J
  rw [hD, hS, smul_smul, div_mul_cancel₀ _ hs]

omit [Nonempty B] in
/-- An invertible sum of preparation and clock-conjugate preparation
extends the reached comparison from its support to every label projection. -/
private theorem commute_of_two_preparations (J E Ω D : Gate B) (a : ℂ)
    (hD : D * Dᴴ = 1) (hDE : Commute D E) (hΩE : Commute Ω E)
    (hJE : Commute (J * Ω) E) (hCov : Dᴴ * J * D = a • J)
    (hCover : IsUnit (Ω + D * Ω * Dᴴ)) : Commute J E := by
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
  have hSum : C * (Ω + D * Ω * Dᴴ) = 0 := by
    rw [Matrix.mul_add, hC, zero_add, ← Matrix.mul_assoc C (D * Ω) Dᴴ,
      ← Matrix.mul_assoc C D Ω, hCD, Matrix.smul_mul, Matrix.mul_assoc D C Ω,
      hC, Matrix.mul_zero, smul_zero, Matrix.zero_mul]
  change J * E = E * J
  exact sub_eq_zero.mp (hCover.mul_right_cancel (hSum.trans (Matrix.zero_mul _).symm))

private theorem labelDiagonal_isUnit {P M : Type} [Fintype P] [DecidableEq P]
    [Fintype M] [DecidableEq M] (A : M → CMatrix P P) (hA : ∀ i, IsUnit (A i)) :
    IsUnit (labelMatrix (Equiv.refl M) A) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨labelMatrix (Equiv.refl M) (fun i => ↑((hA i).unit⁻¹)), ?_⟩
  rw [labelMatrix_mul]
  convert labelMatrix_one using 2
  funext i
  change A i * ↑((hA i).unit⁻¹) = 1
  exact (congrArg (fun Q : CMatrix P P => Q * ↑((hA i).unit⁻¹))
    (hA i).unit_spec.symm).trans (Units.mul_inv _)

/-- The actual clock support sum is invertible when each physical-order
matter block has an invertible preparation sum. -/
theorem ctx_clock_support_sum_isUnit (ctx : QuantumContext B)
    (hBlocks : ∀ c : Qubit, let L := ctx.LA c ⊗ₖ ctx.LB c
      IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ)) :
    let Ω := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
    let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
    IsUnit (Ω + D * Ω * Dᴴ) := by
  let Ω := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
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
  change IsUnit (Ω + D * Ω * Dᴴ)
  rw [hSum]
  exact labelDiagonal_isUnit M (fun i => hBlocks i.1)

private abbrev QMat := CMatrix Qubit Qubit
private abbrev ketProjector (u : Qubit → ℂ) : QMat := Matrix.vecMulVec u (star u)
private abbrev columns (u v : Qubit → ℂ) : QMat :=
  fun i j => if j = 0 then u i else v i

private theorem product_slice_sum_isUnit (u v : Qubit → ℂ) (A₀ A₁ : QMat)
    (huv : IsUnit (columns u v)) (hA : IsUnit A₀) (hB : IsUnit A₁) :
    IsUnit (ketProjector u ⊗ₖ A₀ + ketProjector v ⊗ₖ A₁) := by
  let V := columns u v
  let C (i : Qubit) := if i = 0 then A₀ else A₁
  let E (i : Qubit) : QMat := Matrix.single i i 1
  let pSwap := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm Qubit Qubit)
  have hc (i : Qubit) : IsUnit (C i) := by
    fin_cases i
    · exact hA
    · exact hB
  have hBlock := labelDiagonal_isUnit C hc
  have hS : pSwap (labelMatrix (Equiv.refl Qubit) C) = E 0 ⊗ₖ A₀ + E 1 ⊗ₖ A₁ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change (labelMatrix (Equiv.refl Qubit) C) (b,a) (d,c) = _
    fin_cases a <;> fin_cases c <;>
      simp [labelMatrix, C, E, Matrix.add_apply, Matrix.kroneckerMap_apply]
  have hV0 : V * E 0 * Vᴴ = ketProjector u := by
    ext i j
    simp [V, E, columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  have hV1 : V * E 1 * Vᴴ = ketProjector v := by
    ext i j
    simp [V, E, columns, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  let W : Matter := V ⊗ₖ (1 : QMat)
  have hW : IsUnit W := Matrix.IsUnit.kronecker huv isUnit_one
  have hConj : W * (E 0 ⊗ₖ A₀ + E 1 ⊗ₖ A₁) * Wᴴ =
      ketProjector u ⊗ₖ A₀ + ketProjector v ⊗ₖ A₁ := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, hV0, hV1]
  rw [← hConj, ← hS]
  exact (hW.mul (hBlock.map pSwap.toMonoidHom)).mul hW.star

/-- Two distinct pre- and post-clock pure rays give a faithful sum when
the other matter factor is faithful. -/
theorem onePure_clock_matter_support_sum_isUnit (u : Qubit → ℂ) (τ U V : QMat)
    (hτ : IsUnit τ) (hV : IsUnit V) (hFrame : IsUnit (columns u (U *ᵥ u))) :
    let Ω := ketProjector u ⊗ₖ τ
    let L := U ⊗ₖ V
    IsUnit (Ω + L * Ω * Lᴴ) := by
  dsimp only
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec]
  exact product_slice_sum_isUnit u (U *ᵥ u) τ (V * τ * Vᴴ) hFrame hτ
    ((hV.mul hτ).mul hV.star)

/-- The same support calculation with the pure matter factor at B. -/
theorem onePure_clock_matter_support_sum_isUnit_swap (u : Qubit → ℂ) (τ U V : QMat)
    (hτ : IsUnit τ) (hV : IsUnit V) (hFrame : IsUnit (columns u (U *ᵥ u))) :
    let Ω := τ ⊗ₖ ketProjector u
    let L := V ⊗ₖ U
    IsUnit (Ω + L * Ω * Lᴴ) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm Qubit Qubit)
  have hSwap (X Y : QMat) : e (X ⊗ₖ Y) = Y ⊗ₖ X :=
    swapPathMatrix_kronecker X Y
  have h := (onePure_clock_matter_support_sum_isUnit u τ U V hτ hV hFrame).map e.toMonoidHom
  change IsUnit (e (ketProjector u ⊗ₖ τ + (U ⊗ₖ V) * (ketProjector u ⊗ₖ τ) * (U ⊗ₖ V)ᴴ)) at h
  simp only [Matrix.conjTranspose_kronecker, map_add, map_mul, hSwap] at h
  simpa only [Matrix.conjTranspose_kronecker] using h

/-- If the square and the clocked square both normalize physical order,
a clock support cover eliminates every cross-order entry of the strict
phase. The preparation may be singular. -/
theorem ctx_cross_phase_zero_of_clock_support_cover (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hCover : let Ω := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
      let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
      IsUnit (Ω + D * Ω * Dᴴ))
    (hSquare : NormalizesPhysicalOrder (ctx.T * ctx.T))
    (hClock : NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T))
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i.1 ≠ j.1) : H i j = 0 := by
  obtain ⟨s,hs,hS⟩ := hSquare
  obtain ⟨t,_,hC⟩ := hClock
  let Z : Gate B := outputOrderSign Prod.fst
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let J := reachedOrderReflection ctx
  let Ω := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
  have hU := ctx.hG_unit _ ctx.hT_mem
  have hCov : Dᴴ * J * D = (t / s) • J :=
    clock_covariance_of_two_returns ctx.T D Z hU.2 s t hs hS hC
  apply ctx_phase_edge_zero_of_terminal_populations ctx H hH hKer i j
    (fun e => hij (congrArg Prod.fst e))
  intro k
  let E := labelProjection k
  have hΩ : Commute Ω E := by
    simpa only [Ω, Matrix.diagonal_one] using
      commute_labelProjection_tensor ctx.ω.matrix (fun _ => (1 : ℂ)) k
  have hJΩ : Commute (J * Ω) E := by
    change Commute (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) _
    rw [hCompare]
    exact commute_labelProjection_tensor _ _ k
  have hE := commute_of_two_preparations J E Ω D _ (ctx.hG_unit _ ctx.hD_mem).2
    (clock_commutes_label_projection ctx k) hΩ hJΩ hCov hCover
  have hPull : Commute Z (ctx.Tᴴ * E * ctx.T) :=
    terminal_pullback_commutes_order ctx.T 1 Z E hU (by simp) hE
      (Commute.one_left _) s hs (by simpa only [Matrix.mul_one] using hS)
  have hZero (p q : Path) : (ctx.Tᴴ * E * ctx.T) (q,j) (p,i) = 0 := by
    by_contra hn
    exact order_sign_ne (Ne.symm hij)
      (diagonal_commute_entry (show Commute (Matrix.diagonal _) _ from hPull) hn)
  rw [unitPopulation_zero_power_eq_effect, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  change (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
    (ctx.Tᴴ * E * ctx.T) (q,j) (p,i)) = 0
  simp only [hZero, mul_zero, Finset.sum_const_zero]

/-- Every strict cross-order phase with a clock support cover escapes at
least one of the two proposed order normalizations. -/
theorem ctx_strict_cross_phase_breaks_clocked_or_plain_square (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hCover : let Ω := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
      let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
      IsUnit (Ω + D * Ω * Dᴴ))
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i.1 ≠ j.1) (hEdge : H i j ≠ 0) :
    ¬ (NormalizesPhysicalOrder (ctx.T * ctx.T) ∧
       NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T)) := by
  rintro ⟨hS,hC⟩
  exact hEdge (ctx_cross_phase_zero_of_clock_support_cover ctx K f hCompare hCover hS hC
    H hH hKer i j hij)

/-- On the literal two-bus carrier, the reached comparison supplies the
cross-order edge. With a branchwise clock support cover the plain and
clocked square cannot both normalize physical order. -/
theorem quantum_model_two_bus_strict_breaks_clocked_or_plain_square
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hSource : ctx.ω = m.point.matter)
    (hTerminal : ctx.T = reindexedCircuit m e m.core.word)
    (hCover : ∀ c : Qubit, let L := ctx.LA c ⊗ₖ ctx.LB c
      IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ))
    (H : BusMat (Fin 2)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ (NormalizesPhysicalOrder (ctx.T * ctx.T) ∧
       NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T)) := by
  obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hOrder ctx hSource hTerminal
  have hCross := quantum_model_strict_two_bus_only_cross_order_edges kappa m hBase hShadow hBg
    e hOrder ctx hSource hTerminal H hDiag hNe hKer
  obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    exact hNe (Matrix.ext h)
  exact ctx_strict_cross_phase_breaks_clocked_or_plain_square ctx K f hCompare
    (ctx_clock_support_sum_isUnit ctx hCover) H hH hKer i j (hCross i j hij) hij

/-- The paired order returns exclude the literal strict two-bus shadow
under the branchwise clock support condition. -/
theorem quantum_model_two_bus_clock_support_not_shadowG
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hSource : ctx.ω = m.point.matter)
    (hTerminal : ctx.T = reindexedCircuit m e m.core.word)
    (hCover : ∀ c : Qubit, let L := ctx.LA c ⊗ₖ ctx.LB c
      IsUnit (ctx.ω.matrix + L * ctx.ω.matrix * Lᴴ))
    (hSquare : NormalizesPhysicalOrder (ctx.T * ctx.T))
    (hClock : NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T))
    (H : BusMat (Fin 2)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ ShadowGPredicate m := by
  intro hShadow
  exact quantum_model_two_bus_strict_breaks_clocked_or_plain_square kappa m hBase hShadow hBg
    e hOrder ctx hSource hTerminal hCover H hH hDiag hNe hKer ⟨hSquare,hClock⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureComplete
