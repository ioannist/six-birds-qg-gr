import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexClose
import SixBirdsQGGR.Mediation.PPT2x2

/-!
# Strict B2 at low paired clock ranks

The phase-line tests are used on the square of an active observable and on
mixed population pullbacks. The conclusions are for the original finite
mediator carrier and all positive mediator preparations.
-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedCloseAll

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponentsClose HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR1MixedClose
open HeadlineShadowGQuantumB2NativeR1MixedFinish HeadlineShadowGQuantumB2NativeR1MixedMaster
open HeadlineShadowGQuantumB2NativeR1MixedUncond

open private inQuantumShadowKernel_swap_iff swapWholeMatrix_localLiftA
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private activeUnitary_of_admitted_lift swap_nativeMatterReadout
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private clock_rectangle_entry clock_coefficient activePullback_entry_mul
  activePullback_entry_adj framed_readout
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish
open private observablePullback qubit_unital_star_closed_hyperplane
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private clockEntryFunctional_matUnit
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem liftA_mem_swap (ctx : QuantumContext B) (g : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) : localLiftB g ∈ ctx.swap.G := by
  change swapWholeMatrix (localLiftB g) ∈ ctx.G
  rwa [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]

section DualOrder

/-- A forbidden square within one order forces the common coefficient
of every Hermitian active observable on that order to vanish. -/
private theorem siteB_order_coefficient_zero_of_forbidden_square
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (x y : Label B) (hxy : x ≠ y) (hs : x.1 = y.1)
    (hForbidden : H x y = 0) (hSquare : (H * H) x y ≠ 0)
    (w z : Label B) (hw : w.1 = x.1) (hz : z.1 = x.1) (hEdge : H w z ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) (O : QMat) (hO : O.IsHermitian) :
    ∀ u v, activeHeisenbergBlock g O u v w z = 0 := by
  let a := x.1
  have hne : w ≠ z := fun e => hEdge (e ▸ hd z)
  let C : QMat := fun u v => activeHeisenbergBlock g O u v w z / H w z
  have hRect (u v : Qubit) (i j : Label B) (hij : i ≠ j)
      (hi : i.1 = a) (hj : j.1 = a) :
      activeHeisenbergBlock g O u v i j = C u v * H i j := by
    obtain ⟨r,hr⟩ := clock_rectangle_entry ctx H hd hk g hg a a (hFull _ _) O u v
    have he : C u v = r := by
      change activeHeisenbergBlock g O u v w z / H w z = r
      rw [hr w z hne hw hz, mul_div_cancel_right₀ _ hEdge]
    rw [he, hr i j hij hi hj]
  have hC : Cᴴ = C := by
    ext u v
    have he := activePullback_entry_adj g O v u z w
    rw [hO.eq, hRect v u z w hne.symm hz hw] at he
    have hPhase : star (H z w) = H w z :=
      congrFun (congrFun hH.eq w) z
    have he' := congrArg star he
    rw [star_mul', star_star, hPhase, hRect u v w z hne hw hz] at he'
    exact mul_right_cancel₀ hEdge he'
  have hCrossZero (u v : Qubit) (k : Label B) (hka : k.1 ≠ a) :
      activeHeisenbergBlock g O u v x k = 0 :=
    ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg x k
      (fun e => hka (congrArg Prod.fst e.symm))
      (hCross x k (Ne.symm hka)) (hFull _ _) O u v
  have hTerm (u v t : Qubit) (k : Label B) :
      activeHeisenbergBlock g O u t x k * activeHeisenbergBlock g O t v k y =
        (C u t * C t v) * (H x k * H k y) := by
    by_cases hk' : k.1 = a
    · by_cases hx : k = x
      · subst k
        rw [hRect t v x y hxy rfl hs.symm, hForbidden]
        simp
      · by_cases hy : k = y
        · subst k
          rw [hRect u t x y hxy rfl hs.symm, hForbidden]
          simp
        · rw [hRect u t x k (Ne.symm hx) rfl hk', hRect t v k y hy hk' hs.symm]
          ring
    · rw [hCrossZero u t k hk', hCross x k (Ne.symm hk')]
      simp
  have hC2 : C * C = 0 := by
    ext u v
    have hZero := ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg x y
      hxy hForbidden (hFull _ _) (O * O) u v
    rw [activePullback_entry_mul g
      (mul_eq_one_comm.mp (activeUnitary_of_admitted_lift ctx g (Or.inr hg)))] at hZero
    simp only [hTerm, ← Finset.mul_sum, ← Finset.sum_mul] at hZero
    change (C * C) u v * (H * H) x y = 0 at hZero
    exact (mul_eq_zero.mp hZero).resolve_right hSquare
  have hzC : C = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by rw [hC, hC2])
  intro u v
  rw [hRect u v w z hne hw hz, hzC, Matrix.zero_apply, zero_mul]

private theorem ctx_siteB_diagonal_of_visible_hermitian_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (w z : Label B) (hEdge : H w z ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (hHermitian : ∀ O : QMat, O.IsHermitian →
      ∀ u v, activeHeisenbergBlock g O u v w z = 0) :
    ∀ (O : QMat) (u v : Qubit) (i j : Label B), i ≠ j →
      activeHeisenbergBlock g O u v i j = 0 := by
  have hVisible (O : QMat) (u v : Qubit) :
      activeHeisenbergBlock g O u v w z = 0 := by
    let P := O + Oᴴ
    let Q := Complex.I • (O - Oᴴ)
    have hP : P.IsHermitian := by
      simp [P, Matrix.IsHermitian, Matrix.conjTranspose_add, add_comm]
    have hQ : Q.IsHermitian := by
      simp only [Q, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    have hp := hHermitian P hP u v
    have hq := hHermitian Q hQ u v
    change observablePullback g P (u,w) (v,z) = 0 at hp
    change observablePullback g Q (u,w) (v,z) = 0 at hq
    simp only [P, map_add, Matrix.add_apply] at hp
    simp only [Q, map_smul, map_sub, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul] at hq
    change observablePullback g O (u,w) (v,z) = 0
    have hr := (mul_eq_zero.mp hq).resolve_left Complex.I_ne_zero
    linear_combination (hp + hr) / 2
  intro O u v i j hij
  have hm := ctx_clock_entries_annihilate_of_zero_phase_edge ctx H hd hk g hg w z hEdge
    hVisible i j hij O
  have hUnit : matUnit v u ∈ matterClockSliceSubspace ctx j.1 i.1 := by simp [hFull]
  have he := (Submodule.mem_dualAnnihilator _).mp hm _ hUnit
  simpa only [clockEntryFunctional_matUnit] using he

/-- With full individual rectangles, one forbidden square within either
order kills the active response on both orders. Its vanishing on a visible
edge forces the shared coefficient of every coupled clock test to vanish. -/
theorem ctx_siteB_diagonal_of_dual_order_forbidden_square
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (x y w z : Label B) (hxy : x ≠ y) (hs : x.1 = y.1)
    (hForbidden : H x y = 0) (hSquare : (H * H) x y ≠ 0)
    (hw : w.1 = x.1) (hz : z.1 = x.1) (hEdge : H w z ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∀ (O : QMat) (u v : Qubit) (i j : Label B), i ≠ j →
      activeHeisenbergBlock g O u v i j = 0 := by
  apply ctx_siteB_diagonal_of_visible_hermitian_zero ctx H hd hk hFull w z hEdge g hg
  exact siteB_order_coefficient_zero_of_forbidden_square ctx H hH hd hk hCross hFull
    x y hxy hs hForbidden hSquare w z hw hz hEdge g hg

/-- The dual-order case with a forbidden entry of the phase square
is separable at any pair rank, including paired ranks at most six. -/
theorem quantum_strict_b2_dual_order_forbidden_square_sep
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (x y w z : Label B) (hxy : x ≠ y) (hs : x.1 = y.1)
    (hForbidden : H x y = 0) (hSquare : (H * H) x y ≠ 0)
    (hw : w.1 = x.1) (hz : z.1 = x.1) (hEdge : H w z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  have hNonzero : H ≠ 0 := fun e => hEdge (by simp [e])
  rw [terminalMatter, ← hT]
  apply ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hd hNonzero hk _ _ word hWord ρ
  · intro g hg
    exact ctx_siteB_diagonal_of_dual_order_forbidden_square ctx.swap H hH hd
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hCross hFullA
      x y w z hxy hs hForbidden hSquare hw hz hEdge g (liftA_mem_swap ctx g hg)
  · exact ctx_siteB_diagonal_of_dual_order_forbidden_square ctx H hH hd hk hCross hFullB
      x y w z hxy hs hForbidden hSquare hw hz hEdge

private theorem hermitian_product_trace_im_zero (A C : QMat)
    (hA : A.IsHermitian) (hC : C.IsHermitian) : (A * C).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (A * C).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hC.eq, Matrix.trace_mul_comm]

/-- A nonreal ratio of a visible square entry to its phase entry gives
the same diagonal-orbit conclusion as a forbidden square. Taking the
active trace removes the two diagonal terms from the imaginary part. -/
theorem ctx_siteB_diagonal_of_dual_order_nonreal_square
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (x y : Label B) (hs : x.1 = y.1)
    (hSquare : ((H * H) x y * star (H x y)).im ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∀ (O : QMat) (u v : Qubit) (i j : Label B), i ≠ j →
      activeHeisenbergBlock g O u v i j = 0 := by
  have he : H x y ≠ 0 := fun h => hSquare (by simp [h])
  have hxy : x ≠ y := fun h => he (h ▸ hd y)
  apply ctx_siteB_diagonal_of_visible_hermitian_zero ctx H hd hk hFull x y he g hg
  intro O hO
  let A (i : Label B) : QMat := fun u v => activeHeisenbergBlock g O u v i i
  let C (P : QMat) : QMat := fun u v => activeHeisenbergBlock g P u v x y / H x y
  have hRect (P : QMat) (u v : Qubit) (i j : Label B) (hij : i ≠ j)
      (hi : i.1 = x.1) (hj : j.1 = x.1) :
      activeHeisenbergBlock g P u v i j = C P u v * H i j := by
    obtain ⟨r,hr⟩ := clock_rectangle_entry ctx H hd hk g hg x.1 x.1
      (hFull _ _) P u v
    have hCr : C P u v = r := by
      change activeHeisenbergBlock g P u v x y / H x y = r
      rw [hr x y hxy rfl hs.symm, mul_div_cancel_right₀ _ he]
    rw [hCr, hr i j hij hi hj]
  have hAdjA (i : Label B) : (A i).IsHermitian := by
    ext u v
    change star (activeHeisenbergBlock g O v u i i) = activeHeisenbergBlock g O u v i i
    rw [← activePullback_entry_adj, hO.eq]
  have hAdjC (P : QMat) (hP : P.IsHermitian) : (C P).IsHermitian := by
    ext u v
    have ht := activePullback_entry_adj g P v u y x
    rw [hP.eq, hRect P v u y x hxy.symm hs.symm rfl] at ht
    have ht' := congrArg star ht
    have hHxy : star (H y x) = H x y := congrFun (congrFun hH.eq x) y
    rw [star_mul', star_star, hHxy, hRect P u v x y hxy rfl hs.symm] at ht'
    exact mul_right_cancel₀ he ht'
  have hEach (u v t : Qubit) (k : Label B) :
      activeHeisenbergBlock g O u t x k * activeHeisenbergBlock g O t v k y =
        (C O u t * C O t v) * (H x k * H k y) +
        (if k = x then (A x u t * C O t v) * H x y else 0) +
        (if k = y then (C O u t * A y t v) * H x y else 0) := by
    by_cases hk' : k.1 = x.1
    · by_cases hx : k = x
      · subst k
        rw [hRect O t v x y hxy rfl hs.symm]
        simp [A, hd, hxy, mul_assoc]
      · by_cases hy : k = y
        · subst k
          rw [hRect O u t x y hxy rfl hs.symm]
          simp only [hd, mul_zero, zero_add, if_neg hx, if_true, A]
          ring
        · rw [hRect O u t x k (Ne.symm hx) rfl hk', hRect O t v k y hy hk' hs.symm]
          simp only [hx,hy,if_false,add_zero]
          ring
    · have hne : x ≠ k := fun e => hk' (congrArg Prod.fst e.symm)
      have hn' : k ≠ y := fun e => hk' ((congrArg Prod.fst e).trans hs.symm)
      have hZero := ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg x k
        hne (hCross x k (Ne.symm hk')) (hFull _ _) O u t
      simp [hZero, hCross x k (Ne.symm hk'), hne.symm, hn']
  have hSqEq : H x y • C (O * O) =
      H x y • (A x * C O + C O * A y) + (H * H) x y • (C O * C O) := by
    ext u v
    have h := activePullback_entry_mul g
      (mul_eq_one_comm.mp (activeUnitary_of_admitted_lift ctx g (Or.inr hg))) O O u v x y
    rw [hRect _ u v x y hxy rfl hs.symm] at h
    simp_rw [hEach, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.mul_sum, ← Finset.sum_mul] at h
    change C (O * O) u v * H x y = (C O * C O) u v * (H * H) x y +
      (A x * C O) u v * H x y + (C O * A y) u v * H x y at h
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination h
  have hOO : (O * O).IsHermitian := by
    show (O * O)ᴴ = O * O
    rw [Matrix.conjTranspose_mul, hO.eq]
  have hTrC : (C (O * O)).trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (C (O * O)).trace = _
    rw [← Matrix.trace_conjTranspose, (hAdjC _ hOO).eq]
  have hTrA := hermitian_product_trace_im_zero (A x) (C O) (hAdjA x) (hAdjC O hO)
  have hTrB := hermitian_product_trace_im_zero (C O) (A y) (hAdjC O hO) (hAdjA y)
  have hTrS := hermitian_product_trace_im_zero (C O) (C O) (hAdjC O hO) (hAdjC O hO)
  have hReal : (star (H x y) * H x y).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (star (H x y) * H x y) = _
    rw [star_mul', star_star, mul_comm]
  have ht := congrArg (fun M : QMat => (star (H x y) * M.trace).im) hSqEq
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at ht
  have ht' :
      ((star (H x y) * H x y) * (C (O * O)).trace).im =
        ((star (H x y) * H x y) * ((A x * C O).trace + (C O * A y).trace) +
         ((H * H) x y * star (H x y)) * (C O * C O).trace).im := by
    simpa only [mul_add, mul_assoc, mul_left_comm, mul_comm, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul] using ht
  simp only [Complex.add_im, Complex.mul_im, hTrC, hTrA, hTrB, hTrS, hReal,
    mul_zero, zero_mul, add_zero, zero_add] at ht'
  have hRe := (mul_eq_zero.mp ht'.symm).resolve_left hSquare
  have hZero : (C O * C O).trace = 0 := Complex.ext (by simpa using hRe) (by simpa using hTrS)
  have hGram : ((C O)ᴴ * C O).trace = 0 := by rw [(hAdjC O hO).eq, hZero]
  have hC0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hGram
  intro u v
  rw [hRect O u v x y hxy rfl hs.symm, hC0, Matrix.zero_apply, zero_mul]

/-- Nonreal visible squares give arbitrary-depth dual-order separation
on the full individual rectangles even at small paired rank. -/
theorem quantum_strict_b2_dual_order_nonreal_square_sep
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (x y : Label B) (hs : x.1 = y.1)
    (hSq : ((H * H) x y * star (H x y)).im ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  have hNe : H ≠ 0 := fun e => hSq (by simp [e])
  rw [terminalMatter, ← hT]
  apply ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hd hNe hk _ _ word hWord ρ
  · intro g hg
    exact ctx_siteB_diagonal_of_dual_order_nonreal_square ctx.swap H hH hd
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hCross hFullA
      x y hs hSq g (liftA_mem_swap ctx g hg)
  · exact ctx_siteB_diagonal_of_dual_order_nonreal_square ctx H hH hd hk
      hCross hFullB x y hs hSq

end DualOrder

section MixedProjectors

open private localLiftA_mediator_tensor localLiftB_mediator_tensor commute_orderProj_iff
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

/-- Full span of the reduced population moments determines the cross
blocks of an arbitrary one-site pullback. The individual active matter
clock rectangles are a different span. -/
theorem ctx_cross_population_pullback_zero_of_reduced_span
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (c : Qubit) (S : SiteGate B)
    (hS : Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * W = localLiftB S)
    (i j : Label B) (hij : i ≠ j) (hForbidden : H i j = 0)
    (hSpan : Submodule.span ℂ (Set.range (reducedCrossPopulation ctx j.1 i.1)) = ⊤) :
    localLetterBlock S i j = 0 := by
  let F : QMat →ₗ[ℂ] ℂ := {
    toFun M := (M * localLetterBlock S i j).trace
    map_add' M N := by simp [Matrix.add_mul, Matrix.trace_add]
    map_smul' z M := by simp [Matrix.trace_smul] }
  have hKer : Submodule.span ℂ (Set.range (reducedCrossPopulation ctx j.1 i.1)) ≤
      LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact LinearMap.mem_ker.mpr
      (ctx_cross_population_moments_annihilate_local_pullback ctx H hk W hW c S hS
        i j hij hForbidden n)
  rw [hSpan] at hKer
  ext u v
  have he := LinearMap.mem_ker.mp (hKer (show Matrix.single v u (1 : ℂ) ∈
      (⊤ : Submodule ℂ QMat) from trivial))
  change (Matrix.single v u (1 : ℂ) * localLetterBlock S i j).trace = 0 at he
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_single] at he
  simpa using he

/-- Full reduced cross-population spans give mixed-site commutation
without a factored-column assumption on either local letter. -/
theorem ctx_mixed_order_projectors_commute_of_reduced_span
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFullA : ∀ a b, a ≠ b → matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (hSpan : ∀ a b : Qubit, a ≠ b →
      Submodule.span ℂ (Set.range (reducedCrossPopulation ctx a b)) = ⊤)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (a b : Qubit) :
    ∃ P R : BusMat B,
      g * ((1 : QMat) ⊗ₖ orderProj a) * gᴴ = (1 : QMat) ⊗ₖ P ∧
      h * ((1 : QMat) ⊗ₖ orderProj b) * hᴴ = (1 : QMat) ⊗ₖ R ∧ Commute P R := by
  obtain ⟨P,_,_,hP⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx.swap H hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hCross hFullA g
    (liftA_mem_swap ctx g hg) a
  obtain ⟨R,_,_,hR⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx H hd hk
    hCross hFullB h hh b
  let W := (localLiftA g)ᴴ * localLiftB h
  let S := hᴴ * ((1 : QMat) ⊗ₖ P) * h
  let Q := (1 : QMat) ⊗ₖ orderProj (B := B) b
  have hW : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_adj _ hg) _ hh
  have hS : Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * W = localLiftB S := by
    have he := congrArg localLiftA hP
    simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, localLiftA_mediator_tensor] at he
    calc
      _ = (localLiftB h)ᴴ *
          (localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * (localLiftA g)ᴴ) *
          localLiftB h := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := by
        rw [he]
        simp only [S, ← HeadlineShadowGQFTExclusion.localLiftB_mul,
          ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, localLiftB_mediator_tensor]
  have hCom : Commute Q S := by
    apply (commute_orderProj_iff _ b).mpr
    intro u v i j hij
    have he := ctx_cross_population_pullback_zero_of_reduced_span ctx H hk W hW a S hS
      i j (fun e => hij (congrArg Prod.fst e)) (hCross i j hij) (hSpan j.1 i.1 hij.symm)
    exact congrFun (congrFun he u) v
  have hu := mul_eq_one_comm.mp (activeUnitary_of_admitted_lift ctx h (Or.inr hh))
  have he := congrArg (fun X : SiteGate B => h * X * hᴴ) hCom.eq
  have hQS : h * (Q * S) * hᴴ = (h * Q * hᴴ) * ((1 : QMat) ⊗ₖ P) := by
    calc
      _ = (h * Q * hᴴ) * ((1 : QMat) ⊗ₖ P) * (h * hᴴ) := by
        simp only [S, Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]
  have hSQ : h * (S * Q) * hᴴ = ((1 : QMat) ⊗ₖ P) * (h * Q * hᴴ) := by
    calc
      _ = (h * hᴴ) * ((1 : QMat) ⊗ₖ P) * (h * Q * hᴴ) := by
        simp only [S, Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.one_mul]
  change h * (Q * S) * hᴴ = h * (S * Q) * hᴴ at he
  rw [hQS, hSQ, show h * Q * hᴴ = _ from hR,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at he
  refine ⟨P,R,hP,hR,?_⟩
  ext i j
  simpa [Matrix.kroneckerMap_apply] using (congrFun (congrFun he (0,i)) (0,j)).symm

end MixedProjectors

section BobFrame

omit [Nonempty B] in
/-- A fixed Bob frame can be used for arbitrary Site-A letters, provided
the preparation is block diagonal in that same frame. -/
theorem localCircuit_bob_frame_sep
    (word : List (LocalLetter B)) (F : QMat) (hF : Fᴴ * F = 1)
    (hB : ∀ h, LocalLetter.siteB h ∈ word → PreservesZOnA
      (((Fᴴ ⊗ₖ (1 : BusMat B)) * h) * (F ⊗ₖ (1 : BusMat B))))
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (hDiag : ∀ a b : Path, a.2 ≠ b.2 →
      (((1 : QMat) ⊗ₖ F)ᴴ * ω * ((1 : QMat) ⊗ₖ F)) a b = 0)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (localCircuit word) ω ρ) := by
  let J : BusMat B := 1
  let U : CMatrix Path Path := (1 : QMat) ⊗ₖ F
  let P : Gate B := U ⊗ₖ J
  have hU : Uᴴ * U = 1 := by
    simp [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hF]
  have hP : Pᴴ * P = 1 := by
    simp [P, J, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]
  have hP' := mul_eq_one_comm.mp hP
  let transform : LocalLetter B → LocalLetter B := fun l =>
    match l with
    | .siteA g => .siteA g
    | .siteB h => .siteB ((Fᴴ ⊗ₖ J) * h * (F ⊗ₖ J))
  have hl (l : LocalLetter B) :
      (transform l).toMatrix = Pᴴ * l.toMatrix * P := by
    cases l with
    | siteA g =>
      change localLiftA g = Pᴴ * localLiftA g * P
      have hCom : Commute (localLiftA g) P := by
        dsimp only [P,U,J]
        exact localLiftA_comm_siteB g F
      rw [Matrix.mul_assoc, hCom.eq, ← Matrix.mul_assoc, hP, Matrix.one_mul]
    | siteB h =>
      change localLiftB ((Fᴴ ⊗ₖ J) * h * (F ⊗ₖ J)) = Pᴴ * localLiftB h * P
      rw [← HeadlineShadowGQFTExclusion.localLiftB_mul,
        ← HeadlineShadowGQFTExclusion.localLiftB_mul,
        localLiftB_kronecker, localLiftB_kronecker]
      simp [P, U, J, Matrix.conjTranspose_kronecker]
  have hWord (w : List (LocalLetter B)) :
      localCircuit (w.map transform) = Pᴴ * localCircuit w * P := by
    induction w with
    | nil => simp [localCircuit, hP]
    | cons l w ih =>
      simp only [List.map_cons, localCircuit, ih, hl]
      calc
        _ = Pᴴ * localCircuit w * (P * Pᴴ) * l.toMatrix * P := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hP', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hΩ : (Uᴴ * ω * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hω.mul_mul_conjTranspose_same Uᴴ
  have hRead := oneSite_Z_invariance_B_sep (Uᴴ * ω * U) hΩ
    (fun a c b d h => hDiag (a,b) (c,d) h) (word.map transform)
    (fun h hh => by
      obtain ⟨l,hl',he⟩ := List.mem_map.mp hh
      cases l with
      | siteA g => simp [transform] at he
      | siteB g =>
        change LocalLetter.siteB ((Fᴴ ⊗ₖ J) * g * (F ⊗ₖ J)) = .siteB h at he
        cases he
        exact hB g hl') ρ hρ
  have hOut : P * localCircuit (word.map transform) * Pᴴ = localCircuit word := by
    rw [hWord]
    calc
      _ = (P * Pᴴ) * localCircuit word * (P * Pᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP', Matrix.one_mul, Matrix.mul_one]
  rw [← hOut, show P = U ⊗ₖ (1 : BusMat B) from rfl, framed_readout]
  exact isPSDProductSum_conj_local (1 : QMat) F hRead

end BobFrame

section BobProduct

omit [Nonempty B] in
/-- Product-local Site-B letters give a spectator cut at every word depth.
The Site-A letters may act jointly on Alice and the mediator. -/
theorem bob_product_word_sep
    (word : List (LocalLetter B))
    (hBob : ∀ h, LocalLetter.siteB h ∈ word →
      ∃ (U : QMat) (V : BusMat B), h = U ⊗ₖ V)
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (localCircuit word) ω ρ) :=
  HeadlineShadowGQuantumB2FourVertexClose.oneSite_productLocalB_sep ω hω word hBob ρ hρ

/-- The spectator cut gives terminal PPT for every mediator density. -/
theorem bob_product_word_ppt
    (ctx : QuantumContext B) (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hBob : ∀ h, LocalLetter.siteB h ∈ word →
      ∃ (U : QMat) (V : BusMat B), h = U ⊗ₖ V)
    (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  rw [terminalMatter, ← hT]
  exact isPSDProductSum_ppt
    (bob_product_word_sep word hBob ctx.ω.matrix (isPSDProductSum_of_separable ctx.hSep)
      ρ.matrix ρ.positive)

/-- The native PPT return excludes the positive entanglement threshold
for a terminal realized by a word with product-local Site-B letters. -/
theorem bob_product_word_not_gie
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hBob : ∀ h, LocalLetter.siteB h ∈ word →
      ∃ (U : QMat) (V : BusMat B), h = U ⊗ₖ V)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact bob_product_word_ppt ctx word hT hBob ρ

end BobProduct

section FullSite

open private diagFactor_apply from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

omit [Nonempty B] in
/-- If both a gate and its inverse have a diagonal controlled factor,
the forward matter controls are proportional for any two inputs
participating in a common output row. -/
theorem proportional_controls_of_adjoint_factorization
    (g : SiteGate B) (V W : BusMat B) (U A : Label B → QMat)
    (hg : g = ((1 : QMat) ⊗ₖ V) * diagControlledA U)
    (hg' : gᴴ = ((1 : QMat) ⊗ₖ W) * diagControlledA A)
    (k i j : Label B) (hi : V k i ≠ 0) (hj : V k j ≠ 0) (hUj : U j ≠ 0) :
    ∃ z : ℂ, U i = z • U j := by
  have hBlock (t : Label B) : star (V k t) • (U t)ᴴ = W t k • A k := by
    ext a b
    have h₁ := congrFun (congrFun hg (b,k)) (a,t)
    have h₂ := congrFun (congrFun hg' (a,t)) (b,k)
    simp only [diagFactor_apply, Matrix.conjTranspose_apply] at h₁ h₂
    rw [h₁, star_mul'] at h₂
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply] using h₂
  have hw : W j k ≠ 0 := by
    intro hz
    have he := hBlock j
    rw [hz, zero_smul] at he
    have he' := (smul_eq_zero.mp he).resolve_left (star_ne_zero.mpr hj)
    exact hUj (by simpa using congrArg Matrix.conjTranspose he')
  have hFactor (t : Label B) (ht : V k t ≠ 0) :
      (U t)ᴴ = ((star (V k t))⁻¹ * W t k) • A k := by
    have he := congrArg (fun X : QMat => (star (V k t))⁻¹ • X) (hBlock t)
    simpa only [smul_smul, inv_mul_cancel₀ (star_ne_zero.mpr ht), one_smul] using he
  let d := (star (V k j))⁻¹ * W j k
  let c := ((star (V k i))⁻¹ * W i k) / d
  have hd : d ≠ 0 := mul_ne_zero (inv_ne_zero (star_ne_zero.mpr hj)) hw
  have hRel : (U i)ᴴ = c • (U j)ᴴ := by
    rw [hFactor i hi, hFactor j hj, smul_smul]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hd]
  refine ⟨star c,?_⟩
  simpa only [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_smul] using
    congrArg Matrix.conjTranspose hRel

open private activeControl activeControl_mul activeControl_adjoint
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private localLiftB_mediator_tensor
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

omit [Nonempty B] in
private theorem controlled_label_projection
    (V : BusMat B) (U : Label B → QMat) (hU : ∀ i, U i * (U i)ᴴ = 1)
    (k : Label B) :
    let P := diagProj ({k} : Finset (Label B))
    let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
    g * ((1 : QMat) ⊗ₖ P) * gᴴ = (1 : QMat) ⊗ₖ (V * P * Vᴴ) := by
  intro P g
  let d (i : Label B) : ℂ := if i ∈ ({k} : Finset (Label B)) then 1 else 0
  have hP : (1 : QMat) ⊗ₖ P = activeControl (fun i => d i • (1 : QMat)) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases he : i = j <;>
      simp [P, d, diagProj, activeControl, Matrix.kroneckerMap_apply, he, mul_comm]
  have hConj : diagControlledA U * ((1 : QMat) ⊗ₖ P) * (diagControlledA U)ᴴ =
      (1 : QMat) ⊗ₖ P := by
    rw [hP]
    change activeControl U * activeControl (fun i => d i • (1 : QMat)) *
      (activeControl U)ᴴ = _
    simp only [activeControl_adjoint, activeControl_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hU]
  calc
    _ = ((1 : QMat) ⊗ₖ V) *
        (diagControlledA U * ((1 : QMat) ⊗ₖ P) * (diagControlledA U)ᴴ) *
        (((1 : QMat) ⊗ₖ V)ᴴ) := by
      simp only [g, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hConj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The inverse population of a full-site letter is the transported
rank-one mediator projection, with no contracted matter coefficient. -/
theorem ctx_factored_siteB_inverse_population
    (ctx : QuantumContext B) (V : BusMat B) (U : Label B → QMat)
    (hU : ∀ i, U i * (U i)ᴴ = 1) (k : Label B) :
    compressedEffect ctx.ω.matrix
      (localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U))ᴴ k =
      V * diagProj ({k} : Finset (Label B)) * Vᴴ := by
  apply Eq.trans (Finset.sum_singleton _ _).symm
  apply sum_compressedEffect_subset_eq_proj _ ctx.ω.trace_one
  have h := congrArg localLiftB (controlled_label_projection V U hU k)
  simpa only [Matrix.conjTranspose_conjTranspose,
    ← HeadlineShadowGQFTExclusion.localLiftB_mul,
    ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, localLiftB_mediator_tensor] using h

/-- If two vertices incident to the phase graph have a forbidden
edge between them, the mediator columns of every admitted factored
letter are monomial. A non-diagonal rank-one projection on the
phase line would instead give a clique on all incident vertices. -/
theorem ctx_factored_siteB_column_monomial_of_nonclique_phase
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y u v : Label B) (hne : x ≠ y) (hxy : H x y = 0)
    (hx : H x u ≠ 0) (hy : H y v ≠ 0)
    (V : BusMat B) (U : Label B → QMat) (hU : ∀ i, U i * (U i)ᴴ = 1)
    (hG : localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ∈ ctx.G) :
    ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0 := by
  intro k
  let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
  let P := V * diagProj ({k} : Finset (Label B)) * Vᴴ
  have hH0 : H ≠ 0 := fun e => hx (by simp [e])
  obtain ⟨d,c,hL⟩ := compressedEffect_in_L_real ctx H hH hd hH0 hk
    (localLiftB g)ᴴ (ctx.hG_adj _ hG) k
  rw [show compressedEffect ctx.ω.matrix (localLiftB g)ᴴ k = P from
    ctx_factored_siteB_inverse_population ctx V U hU k] at hL
  have hP (i j : Label B) : P i j = V i k * star (V j k) := by
    dsimp only [P, diagProj]
    rw [Matrix.mul_apply]
    simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_ite]
  have he (i j : Label B) (hij : i ≠ j) : V i k * star (V j k) = (c : ℂ) * H i j := by
    rw [← hP, hL]
    simp [Matrix.diagonal_apply_ne _ hij]
  have hc : (c : ℂ) = 0 := by
    by_contra hc
    have hhx : x ≠ u := fun e => hx (e ▸ hd u)
    have hhy : y ≠ v := fun e => hy (e ▸ hd v)
    have hVx := left_ne_zero_of_mul (he x u hhx ▸ mul_ne_zero hc hx)
    have hVy := left_ne_zero_of_mul (he y v hhy ▸ mul_ne_zero hc hy)
    exact mul_ne_zero hVx (star_ne_zero.mpr hVy) (by rw [he x y hne, hxy, mul_zero])
  intro i j hij
  rcases mul_eq_zero.mp (by rw [he i j hij, hc, zero_mul]) with h | h
  · exact Or.inl h
  · exact Or.inr (star_eq_zero.mp h)

/-- In particular, the full site of an IG profile with a non-clique
phase has monomial mediator columns, independently of Site A. -/
theorem ctx_IG_full_siteB_column_monomial
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (ho : x.1 ≠ y.1) (he : H x y ≠ 0)
    (p q u v : Label B) (hne : p ≠ q) (hpq : H p q = 0)
    (hp : H p u ≠ 0) (hq : H q v ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0 := by
  obtain ⟨V,U,hV,hU,rfl⟩ := ctx_full_siteB_gate_factorization ctx H hH hd hk hFull hr x y ho he g hg
  exact ⟨V,U,hV,hU,rfl,ctx_factored_siteB_column_monomial_of_nonclique_phase
    ctx H hH hd hk p q u v hne hpq hp hq V U (fun i => (hU i).2) hg⟩

end FullSite


section Balanced

omit [Nonempty B] in
/-- In the balanced case, an observable edge prevents same-label
active flips at both endpoints. Otherwise the flip functional would
have a unital, multiplicatively closed, adjoint-closed hyperplane as
its kernel in the qubit matrix algebra. -/
theorem active_same_label_flip_zero_of_balanced_edge
    (g : SiteGate B) (hg : gᴴ * g = 1)
    (hFlip : ∀ (O : QMat) (i j : Label B), i ≠ j → activeHeisenbergBlock g O 0 1 i j = 0)
    (i j : Label B) (hij : i ≠ j)
    (hD : ∀ O, activeHeisenbergBlock g O 1 1 i j =
      -activeHeisenbergBlock g O 0 0 i j)
    (O₀ : QMat) (hEdge : activeHeisenbergBlock g O₀ 0 0 i j ≠ 0) :
    ∀ O, activeHeisenbergBlock g O 0 1 i i = 0 ∧ activeHeisenbergBlock g O 0 1 j j = 0 := by
  let A (O : QMat) := activeHeisenbergBlock g O 0 0 i j
  let C (O : QMat) := activeHeisenbergBlock g O 0 0 j i
  have hA : A O₀ ≠ 0 := hEdge
  have hC : C O₀ᴴ ≠ 0 := by
    change activeHeisenbergBlock g O₀ᴴ 0 0 j i ≠ 0
    rw [activePullback_entry_adj]
    exact star_ne_zero.mpr hEdge
  have hD' (O : QMat) : activeHeisenbergBlock g O 1 1 j i = -C O := by
    have he := hD Oᴴ
    rw [activePullback_entry_adj, activePullback_entry_adj, ← star_neg] at he
    exact star_injective he
  obtain ⟨α,β,hAB⟩ := activeHeisenberg_flip_proportional_of_diagonal_residual g
    (mul_eq_one_comm.mp hg) hFlip i j hij 1 (-1) (by norm_num) (by norm_num) A O₀ hA
    (fun O => (one_mul (A O)).symm) (fun O => by simpa only [neg_one_mul] using hD O)
  obtain ⟨γ,δ,hCD⟩ := activeHeisenberg_flip_proportional_of_diagonal_residual g
    (mul_eq_one_comm.mp hg) hFlip j i hij.symm 1 (-1) (by norm_num) (by norm_num) C O₀ᴴ hC
    (fun O => (one_mul (C O)).symm) (fun O => by simpa only [neg_one_mul] using hD' O)
  have hRel : β = α := by
    have he := activeHeisenberg_flip_product_relation g (mul_eq_one_comm.mp hg)
      hFlip i j hij O₀ O₀
    rw [(hAB O₀).1, (hAB O₀).2, hD O₀] at he
    change A O₀ * (β * A O₀) + α * A O₀ * (-A O₀) = 0 at he
    have h := mul_eq_zero.mp (show A O₀ * A O₀ * (β - α) = 0 by linear_combination he)
    exact sub_eq_zero.mp (h.resolve_left (mul_ne_zero hA hA))
  let f : QMat →ₗ[ℂ] ℂ :=
    (LinearMap.proj (1,i)).comp ((LinearMap.proj (0,i)).comp (observablePullback g))
  have hf (O : QMat) : f O = activeHeisenbergBlock g O 0 1 i i := rfl
  have fZero (O : QMat) : f O = 0 := by
    by_cases hα : α = 0
    · simpa only [hf, hα, zero_mul] using (hAB O).1
    have hδ : δ ≠ 0 := by
      intro he
      have hx := (hAB O₀).1
      rw [(hCD O₀).2, he, zero_mul] at hx
      exact mul_ne_zero hα hA hx.symm
    apply qubit_unital_star_closed_hyperplane f ?_ ?_ ?_ O
    · rw [hf]
      simp [activeHeisenbergBlock, hg, Matrix.one_apply_ne
        (show ((0 : Qubit),i) ≠ (1,i) from fun e => (by decide : (0 : Qubit) ≠ 1) (congrArg Prod.fst e))]
    · intro P Q hP hQ
      rw [hf] at hP hQ ⊢
      rw [activePullback_entry_mul g (mul_eq_one_comm.mp hg), Fin.sum_univ_two]
      have hfirst : (∑ k : Label B, activeHeisenbergBlock g P 0 0 i k *
          activeHeisenbergBlock g Q 0 1 k i) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases he : k = i
        · subst k
          rw [hQ, mul_zero]
        · rw [hFlip Q k i he, mul_zero]
      have hsecond : (∑ k : Label B, activeHeisenbergBlock g P 0 1 i k *
          activeHeisenbergBlock g Q 1 1 k i) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases he : k = i
        · subst k
          rw [hP, zero_mul]
        · rw [hFlip P i k (Ne.symm he), zero_mul]
      rw [hfirst, hsecond, add_zero]
    · intro P hp
      rw [hf, (hCD P).2] at hp
      have hz : C P = 0 := (mul_eq_zero.mp hp).resolve_left hδ
      rw [hf, (hAB Pᴴ).1]
      change α * activeHeisenbergBlock g Pᴴ 0 0 i j = 0
      rw [activePullback_entry_adj, show activeHeisenbergBlock g P 0 0 j i = 0 from hz,
        star_zero, mul_zero]
  intro O
  refine ⟨fZero O,?_⟩
  rw [(hAB O).2, hRel, ← (hAB O).1]
  exact fZero O

/-- A common balanced annihilator and zero cross-order response turn
every nonzero same-order edge into a transfer with zero diagonal flips
at its two endpoints. The shared phase condition is used at a visible
cross edge for the whole admitted gate. -/
theorem ctx_balanced_same_order_edge_no_flip
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hBal : ∀ a (f : Module.Dual ℂ QMat), f ∈ (matterClockSliceSubspace ctx a a).dualAnnihilator →
      f (matUnit 1 0) = 0 ∧ f (matUnit 1 1) = -f (matUnit 0 0))
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (hCross : ∀ (O : QMat) (u v : Qubit) (i j : Label B), i.1 ≠ j.1 →
      activeHeisenbergBlock g O u v i j = 0)
    (i j : Label B) (hij : i ≠ j)
    (O₀ : QMat) (hEdge : activeHeisenbergBlock g O₀ 0 0 i j ≠ 0) :
    ∀ O, activeHeisenbergBlock g O 0 1 i i = 0 ∧ activeHeisenbergBlock g O 0 1 j j = 0 := by
  have hLine (O : QMat) (k l : Label B) (hkl : k ≠ l) :
      activeHeisenbergBlock g O 0 1 k l = 0 ∧
      activeHeisenbergBlock g O 1 1 k l = -activeHeisenbergBlock g O 0 0 k l := by
    by_cases hs : k.1 = l.1
    · have hm := ctx_clock_entries_annihilate_of_zero_phase_edge ctx H hd hk g hg x y he
        (fun P u v => hCross P u v x y hxy) k l hkl O
      rw [← hs] at hm
      simpa only [clockEntryFunctional_matUnit] using hBal k.1 _ hm
    · rw [hCross O 0 1 k l hs, hCross O 1 1 k l hs, hCross O 0 0 k l hs, neg_zero]
      exact ⟨rfl,rfl⟩
  exact active_same_label_flip_zero_of_balanced_edge g
    (activeUnitary_of_admitted_lift ctx g (Or.inr hg))
    (fun O k l hkl => (hLine O k l hkl).1) i j hij
    (fun O => (hLine O i j hij).2) O₀ hEdge

end Balanced

section ProductPreparation

private theorem qubit_trace_square (A : QMat) (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : Qubit, ((hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  let U : QMat := hA.eigenvectorUnitary
  let d (i : Qubit) : ℂ := hA.eigenvalues i
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hDiag : A = U * Matrix.diagonal d * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have hSq : A * A = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
    conv_lhs => rw [hDiag]
    calc
      _ = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, ← Matrix.mul_assoc]
  rw [hSq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [d, pow_two, Complex.ofReal_mul]

private theorem qubit_pure_of_trace_square (A : QMat) (hA : A.IsHermitian)
    (ht : A.trace = 1) (hSq : (A * A).trace = 1) :
    ∃ u : Qubit → ℂ, u ≠ 0 ∧ A = Matrix.vecMulVec u (star u) := by
  let e := hA.eigenvalues
  have hSum : e 0 + e 1 = 1 := by
    have he := hA.trace_eq_sum_eigenvalues
    simp only [ht, Fin.sum_univ_two] at he
    dsimp only [e]
    simpa only [Complex.one_re, Complex.add_re, Complex.ofReal_re] using
      (congrArg Complex.re he).symm
  have hProd : e 0 * e 1 = 0 := by
    have he := qubit_trace_square A hA
    simp only [hSq, Fin.sum_univ_two] at he
    have hReal : e 0 ^ 2 + e 1 ^ 2 = 1 := by
      dsimp only [e]
      exact_mod_cast he.symm
    nlinarith [congrArg (· ^ 2) hSum]
  obtain ⟨k,hk⟩ : ∃ k : Qubit, ∀ i : Qubit, e i = if k = i then 1 else 0 := by
    rcases mul_eq_zero.mp hProd with h0 | h1
    · refine ⟨1,fun i => ?_⟩
      fin_cases i
      · simpa using h0
      · simpa using (show e 1 = 1 by linarith)
    · refine ⟨0,fun i => ?_⟩
      fin_cases i
      · simpa using (show e 0 = 1 by linarith)
      · simpa using h1
  let V : QMat := hA.eigenvectorUnitary
  let u : Qubit → ℂ := fun i => V i k
  have hA' : A = V * Matrix.diagonal (fun i => (e i : ℂ)) * Vᴴ := by
    simpa only [V, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have he : A = Matrix.vecMulVec u (star u) := by
    rw [hA']
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, hk k, u]
    · intro a _ ha
      rw [Matrix.mul_diagonal, hk a, if_neg (Ne.symm ha), Complex.ofReal_zero,
        mul_zero, zero_mul]
    · simp
  refine ⟨u,fun hu => ?_,he⟩
  simp [he,hu] at ht

private theorem qubit_density_purity_le_one (S : Density Qubit) :
    (S.matrix * S.matrix).trace.re ≤ 1 := by
  let hS := S.positive.isHermitian
  let e := hS.eigenvalues
  have he : e 0 + e 1 = 1 := by
    have h := hS.trace_eq_sum_eigenvalues
    simp only [S.trace_one, Fin.sum_univ_two] at h
    dsimp only [e]
    simpa only [Complex.one_re, Complex.add_re, Complex.ofReal_re] using
      (congrArg Complex.re h).symm
  rw [qubit_trace_square _ hS]
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re]
  nlinarith [mul_nonneg (S.positive.eigenvalues_nonneg 0) (S.positive.eigenvalues_nonneg 1),
    congrArg (· ^ 2) he]

private theorem trace_square_re_cast (A : QMat) (hA : A.IsHermitian) :
    (((A * A).trace.re : ℝ) : ℂ) = (A * A).trace := by
  rw [qubit_trace_square A hA, ← Complex.ofReal_sum, Complex.ofReal_re]

private theorem trace_square_pos (A : QMat) (hA : A.IsHermitian) (hn : A ≠ 0) :
    0 < (A * A).trace.re := by
  have he : (A * A).PosSemidef := by
    simpa only [hA.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  have h0 := (Complex.nonneg_iff.mp he.trace_nonneg).1
  refine lt_of_le_of_ne h0 (Ne.symm fun h => ?_)
  have ht : (A * A).trace = 0 := by rw [← trace_square_re_cast A hA, h, Complex.ofReal_zero]
  apply hn
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  simpa only [hA.eq] using (Matrix.PosSemidef.trace_eq_zero_iff he).mp ht

private theorem hermitian_real_smul (A : QMat) (hA : A.IsHermitian) (t : ℝ) :
    (t • A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
    show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t]
  rw [show star (A j i) = A i j from congrFun (congrFun hA.eq i) j]

/-- Two distinct trace-one qubit preparations of equal purity determine
two rank-one endpoints. The original preparation is their convex
combination, and each endpoint belongs to the complex span of the two
preparations. -/
theorem qubit_pure_slices_of_equal_purity
    (A C : Density Qubit) (hNe : A.matrix ≠ C.matrix)
    (hPurity : (A.matrix * A.matrix).trace = (C.matrix * C.matrix).trace) :
    ∃ (u v : Qubit → ℂ) (p q : ℝ), u ≠ 0 ∧ v ≠ 0 ∧ 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧
      A.matrix = p • Matrix.vecMulVec u (star u) + q • Matrix.vecMulVec v (star v) ∧
      Matrix.vecMulVec u (star u) ∈ Submodule.span ℂ ({A.matrix,C.matrix} : Set QMat) ∧
      Matrix.vecMulVec v (star v) ∈ Submodule.span ℂ ({A.matrix,C.matrix} : Set QMat) := by
  let P : QMat := (1/2 : ℝ) • (A.matrix + C.matrix)
  let D : QMat := (1/2 : ℝ) • (A.matrix - C.matrix)
  have hP : P.IsHermitian := by
    simpa only [P] using
      hermitian_real_smul _ (A.positive.isHermitian.add C.positive.isHermitian) (1/2)
  have hD : D.IsHermitian := by
    simpa only [D] using
      hermitian_real_smul _ (A.positive.isHermitian.sub C.positive.isHermitian) (1/2)
  have hPTr : P.trace = 1 := by
    simp [P, Matrix.trace_smul, Matrix.trace_add, A.trace_one, C.trace_one, Complex.real_smul]
    norm_num
  have hDTr : D.trace = 0 := by
    simp [D, Matrix.trace_smul, Matrix.trace_sub, A.trace_one, C.trace_one]
  have hA : P + D = A.matrix := by dsimp only [P, D]; module
  have hC : P - D = C.matrix := by dsimp only [P, D]; module
  have hD0 : D ≠ 0 := by
    intro h
    exact hNe (by rw [← hA, ← hC, h, add_zero, sub_zero])
  let a := (P * P).trace.re
  let b := (D * D).trace.re
  have hb : 0 < b := trace_square_pos D hD hD0
  have hTrace (t : ℝ) : ((P + t • D) * (P + t • D)).trace =
      (P * P).trace + 2 * (t : ℂ) * (P * D).trace + (t : ℂ)^2 * (D * D).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_mul_comm D P, Complex.real_smul]
    ring
  have hZero : (P * D).trace = 0 := by
    have h0 := hTrace 1
    have h1 := hTrace (-1)
    simp only [one_smul, Complex.ofReal_one] at h0
    simp only [neg_smul, one_smul, ← sub_eq_add_neg, Complex.ofReal_neg, Complex.ofReal_one] at h1
    rw [hA] at h0
    rw [hC, ← hPurity] at h1
    linear_combination (h0 - h1) / (-4)
  have hab : a + b ≤ 1 := by
    have he := hTrace 1
    rw [one_smul, hA, hZero] at he
    simp only [mul_zero, add_zero, Complex.ofReal_one, one_pow, one_mul] at he
    have h := qubit_density_purity_le_one A
    rw [he, Complex.add_re] at h
    exact h
  let r := Real.sqrt ((1 - a) / b)
  have hr1 : 1 ≤ r := by
    have he : 1 ≤ (1 - a) / b := (le_div_iff₀ hb).mpr (by linarith)
    simpa [r] using Real.sqrt_le_sqrt he
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hrSq : r ^ 2 * b = 1 - a := by
    dsimp only [r]
    rw [Real.sq_sqrt (div_nonneg (by linarith) hb.le), div_mul_cancel₀ _ hb.ne']
  have hPure (t : ℝ) (ht : t ^ 2 * b = 1 - a) :
      ∃ u : Qubit → ℂ, u ≠ 0 ∧ P + t • D = Matrix.vecMulVec u (star u) := by
    have hHerm := hP.add (hermitian_real_smul D hD t)
    apply qubit_pure_of_trace_square _ hHerm
    · simp [Matrix.trace_add, Matrix.trace_smul, hPTr, hDTr]
    · rw [hTrace, hZero, mul_zero, add_zero, ← trace_square_re_cast P hP,
        ← trace_square_re_cast D hD, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_add]
      change ((a + t ^ 2 * b : ℝ) : ℂ) = 1
      rw [ht]
      norm_num
  obtain ⟨u,hu,huP⟩ := hPure r hrSq
  obtain ⟨v,hv,hvP⟩ := hPure (-r) (by rw [neg_sq, hrSq])
  let p := (1 + r⁻¹) / 2
  let q := (1 - r⁻¹) / 2
  have hInv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  have hDiff : p * r + q * (-r) = 1 := by
    dsimp only [p, q]
    field_simp [hr.ne']
    ring
  have hSpan : ∀ t : ℝ, P + t • D ∈ Submodule.span ℂ ({A.matrix,C.matrix} : Set QMat) := by
    intro t
    let L := Submodule.span ℂ ({A.matrix,C.matrix} : Set QMat)
    have ha : A.matrix ∈ L := Submodule.subset_span (by simp)
    have hc : C.matrix ∈ L := Submodule.subset_span (by simp)
    have hP' : P ∈ L := by
      simpa only [P, Complex.real_smul] using L.smul_mem ((1/2 : ℝ) : ℂ) (L.add_mem ha hc)
    have hD' : D ∈ L := by
      simpa only [D, Complex.real_smul] using L.smul_mem ((1/2 : ℝ) : ℂ) (L.sub_mem ha hc)
    exact L.add_mem hP' (by simpa only [Complex.real_smul] using L.smul_mem (t : ℂ) hD')
  refine ⟨u,v,p,q,hu,hv,hp,hq,hpq,hA.symm.trans ?_,huP ▸ hSpan r,hvP ▸ hSpan (-r)⟩
  rw [← huP, ← hvP]
  calc
    _ = (p + q) • P + (p * r + q * (-r)) • D := by rw [hpq, hDiff, one_smul, one_smul]
    _ = _ := by module

end ProductPreparation

section ProductReturn

private theorem density_conj_same_purity (A : Density Qubit) (U : QMat) (hU : Uᴴ * U = 1) :
    let C := U * A.matrix * Uᴴ
    (C * C).trace = (A.matrix * A.matrix).trace := by
  intro C
  have hSq : C * C = U * (A.matrix * A.matrix) * Uᴴ := by
    calc
      _ = U * A.matrix * (Uᴴ * U) * A.matrix * Uᴴ := by
        simp only [C, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, ← Matrix.mul_assoc]
  rw [hSq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private theorem localPreparationSpan_of_pure_or_moved
    (K : Set QMat) (hOne : (1 : QMat) ∈ K) (A : Density Qubit)
    (hMove : (A.matrix * A.matrix).trace = 1 ∨
      ∃ U ∈ K, Uᴴ * U = 1 ∧ U * A.matrix * Uᴴ ≠ A.matrix) :
    ∃ (u : Qubit → Qubit → ℂ) (p : Qubit → ℝ),
      (∀ i, u i ≠ 0) ∧ (∀ i, 0 ≤ p i) ∧
      A.matrix = ∑ i, p i • Matrix.vecMulVec (u i) (star (u i)) ∧
      ∀ i, p i ≠ 0 → Matrix.vecMulVec (u i) (star (u i)) ∈ localPreparationSpan K A.matrix := by
  rcases hMove with hPure | ⟨U,hUK,hU,hNe⟩
  · obtain ⟨u,hu,hEq⟩ := qubit_pure_of_trace_square _ A.positive.isHermitian A.trace_one hPure
    refine ⟨fun _ => u,fun _ => 1/2,fun _ => hu,fun _ => by norm_num,?_,?_⟩
    · rw [Fin.sum_univ_two, ← add_smul, hEq]
      norm_num
    · intro i _
      rw [← hEq]
      exact localPreparationSpan_contains_preparation K hOne _
  · let C : Density Qubit :=
      ⟨U * A.matrix * Uᴴ, A.positive.mul_mul_conjTranspose_same U, by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, A.trace_one]⟩
    obtain ⟨u,v,p,q,hu,hv,hp,hq,_,he,hpu,hpv⟩ :=
      qubit_pure_slices_of_equal_purity A C (Ne.symm hNe)
        (density_conj_same_purity A U hU).symm
    let w : Qubit → Qubit → ℂ := fun i => if i = 0 then u else v
    let f : Qubit → ℝ := fun i => if i = 0 then p else q
    have hLe : Submodule.span ℂ ({A.matrix,C.matrix} : Set QMat) ≤
        localPreparationSpan K A.matrix := by
      apply Submodule.span_le.mpr
      intro x hx
      rcases hx with (rfl | rfl)
      · exact localPreparationSpan_contains_preparation K hOne _
      · exact Submodule.subset_span ⟨U,hUK,rfl⟩
    refine ⟨w,f,?_,?_,?_,?_⟩
    · intro i
      fin_cases i <;> simp [w,hu,hv]
    · intro i
      fin_cases i <;> simp [f,hp,hq]
    · simpa [Fin.sum_univ_two,w,f] using he
    · intro i _
      fin_cases i
      · simpa [w] using hLe hpu
      · simpa [w] using hLe hpv

/-- Strict-B2 product return for all finite buses. A pure local factor
needs the identity. Each mixed factor needs one admitted matter-only
unitary moving its density, with arbitrary rotation angle. -/
theorem ctx_product_terminal_sep_of_pure_or_moved_factors
    (ctx : QuantumContext B) (A C : Density Qubit)
    (hω : ctx.ω.matrix = A.matrix ⊗ₖ C.matrix)
    (hA : (A.matrix * A.matrix).trace = 1 ∨ ∃ U ∈ siteAMatterControls ctx,
      Uᴴ * U = 1 ∧ U * A.matrix * Uᴴ ≠ A.matrix)
    (hC : (C.matrix * C.matrix).trace = 1 ∨ ∃ U ∈ siteBMatterControls ctx,
      Uᴴ * U = 1 ∧ U * C.matrix * Uᴴ ≠ C.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  obtain ⟨u,p,hu,hp,heA,hsA⟩ :=
    localPreparationSpan_of_pure_or_moved _ (one_mem_siteAMatterControls ctx) A hA
  obtain ⟨v,q,hv,hq,heC,hsC⟩ :=
    localPreparationSpan_of_pure_or_moved _ (one_mem_siteBMatterControls ctx) C hC
  apply ctx_product_terminal_sep_of_preparation_controls ctx u v hu hv p q hp hq
    _ _ _ H hH hd hk word hWord hT ρ
  · exact (hω.trans (congrArg₂ (fun X Y : QMat => X ⊗ₖ Y) heA heC))
  · simpa only [← heA] using hsA
  · simpa only [← heC] using hsC

open private product_relative_clock_not_commute from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1Mixed

private theorem relative_clock_adjoint_unit (L : Qubit → QMat)
    (hL : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1) :
    ((L 1)ᴴ * L 0)ᴴ * ((L 1)ᴴ * L 0) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (L 1), (hL 1).2, Matrix.one_mul, (hL 0).1]

/-- A product factor that is non-scalar is moved by its relative local
clock under the context's same-ray guard. Only admission of the two
matter-only relative clocks is required for the mixed factors. -/
theorem ctx_product_terminal_sep_of_admitted_relative_clocks
    (ctx : QuantumContext B) (A C : Density Qubit)
    (hω : ctx.ω.matrix = A.matrix ⊗ₖ C.matrix)
    (hA : (A.matrix * A.matrix).trace = 1 ∨
      (∀ z : ℂ, A.matrix ≠ z • (1 : QMat)) ∧ ((ctx.LA 1)ᴴ * ctx.LA 0) ∈ siteAMatterControls ctx)
    (hC : (C.matrix * C.matrix).trace = 1 ∨
      (∀ z : ℂ, C.matrix ≠ z • (1 : QMat)) ∧ ((ctx.LB 1)ᴴ * ctx.LB 0) ∈ siteBMatterControls ctx)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  have hω' : ctx.swap.ω.matrix = C.matrix ⊗ₖ A.matrix := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω]
    ext ⟨a,b⟩ ⟨c,d⟩
    exact mul_comm _ _
  have hMove (U F : QMat) (hU : Uᴴ * U = 1) (hN : ¬ Commute F U) :
      U * F * Uᴴ ≠ F := by
    intro he
    apply hN
    change F * U = U * F
    have hr := congrArg (fun M : QMat => M * U) he
    simpa only [Matrix.mul_assoc, hU, Matrix.mul_one] using hr.symm
  apply ctx_product_terminal_sep_of_pure_or_moved_factors ctx A C hω _ _ H hH hd hk
    word hWord hT ρ
  · rcases hA with h | ⟨hNS,hMem⟩
    · exact Or.inl h
    · refine Or.inr ⟨_,hMem,relative_clock_adjoint_unit ctx.LA ctx.hLA_unit,?_⟩
      exact hMove _ _ (relative_clock_adjoint_unit ctx.LA ctx.hLA_unit)
        (product_relative_clock_not_commute ctx.swap C.matrix A.matrix C.positive A.positive hNS hω')
  · rcases hC with h | ⟨hNS,hMem⟩
    · exact Or.inl h
    · refine Or.inr ⟨_,hMem,relative_clock_adjoint_unit ctx.LB ctx.hLB_unit,?_⟩
      exact hMove _ _ (relative_clock_adjoint_unit ctx.LB ctx.hLB_unit)
        (product_relative_clock_not_commute ctx A.matrix C.matrix A.positive C.positive hNS hω)

end ProductReturn

section SignedWord

open private signedSwapRat signedSwapSourceRat replicateOnPhysicalOrders_mul
  replicateOnPhysicalOrders_readout replicateOnPhysicalOrders_cross_zero
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
open private nativeMatterReadout_single from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

/-- Two arbitrary Bob controls indexed by a two-label mediator. -/
def twoLabelBobControl (U : Qubit → QMat) : CMatrix (Whole Qubit) (Whole Qubit) :=
  fun p q => if p.1.1 = q.1.1 ∧ p.2 = q.2 then U p.2 p.1.2 q.1.2 else 0

private theorem signed_word_entry (U V : Qubit → QMat) (a b t c d k : Qubit) :
    (twoLabelBobControl U * signedSwapGate * twoLabelBobControl V) ((a,b),t) ((c,d),k) =
      if a = k ∧ t = c then
        (if k = 1 ∧ c = 1 then (-1 : ℂ) else 1) * (U t * V k) b d
      else 0 := by
  fin_cases a <;> fin_cases t <;> fin_cases c <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, twoLabelBobControl,
      signedSwapGate, signedSwapRat]; ring

private theorem signed_source_same_alice (a b d : Qubit) :
    signedSwapSource (a,b) (a,d) = (1/4 : ℂ) * (1 : QMat) b d := by
  by_cases he : b = d <;> simp [signedSwapSource, signedSwapSourceRat, Matrix.one_apply, he]

/-- The arbitrary-control signed word detects the difference of two
conjugations of the right-letter relative Bob unitary. -/
theorem signed_word_clock_control_readout (U V : Qubit → QMat) (b d : Qubit) :
    nativeMatterReadout (twoLabelBobControl U * signedSwapGate * twoLabelBobControl V)
      signedSwapSource (Matrix.single (0 : Qubit) 1 1) (0,b) (1,d) =
      (1/4 : ℂ) * ((U 0 * (V 0 * (V 1)ᴴ) * (U 0)ᴴ) -
        (U 1 * (V 0 * (V 1)ᴴ) * (U 1)ᴴ)) b d := by
  let W := twoLabelBobControl U * signedSwapGate * twoLabelBobControl V
  have hBlock (t k : Qubit) : matterBlock W t k =
      ((if k = 1 ∧ t = 1 then (-1 : ℂ) else 1) •
        (Matrix.single k t (1 : ℂ) ⊗ₖ (U t * V k))) := by
    ext ⟨a,b'⟩ ⟨c,d'⟩
    change W ((a,b'),t) ((c,d'),k) = _
    dsimp only [W]
    rw [signed_word_entry]
    have hk : k = a ↔ a = k := eq_comm
    simp only [Matrix.single_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, hk]
    by_cases ha : a = k <;> by_cases hc : t = c <;> simp [ha, hc]
  change nativeMatterReadout W signedSwapSource (Matrix.single 0 1 1) (0,b) (1,d) = _
  rw [nativeMatterReadout_single]
  simp_rw [hBlock]
  rw [Matrix.sum_apply, Fin.sum_univ_two, Matrix.sub_apply]
  simp only [zero_ne_one, and_false, false_and, and_self, if_false,
    if_true, one_smul, neg_smul, Matrix.conjTranspose_neg, Matrix.mul_neg,
    Matrix.neg_apply]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    signed_source_same_alice]
  ring

/-- For the replicated signed swap, the longer word forces a clock-
dressed relative commutator to vanish. Independent left and right
controlled letters may be used. -/
theorem ctx_signed_word_relative_controls_commute
    (ctx : QuantumContext Qubit) (H : BusMat Qubit)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hω : ctx.ω.matrix = signedSwapSource)
    (x y : Label Qubit) (hxy : x.1 ≠ y.1) (hEdge : H y x ≠ 0)
    (hg : replicateOnPhysicalOrders signedSwapGate ∈ ctx.G)
    (U V : Qubit → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hLeft : replicateOnPhysicalOrders (twoLabelBobControl U) ∈ ctx.G)
    (D R : Gate Qubit) (hD : D ∈ ctx.G) (hR : R ∈ ctx.G)
    (hConj : D * R * Dᴴ = replicateOnPhysicalOrders (twoLabelBobControl V)) :
    Commute ((U 1)ᴴ * U 0) (V 0 * (V 1)ᴴ) := by
  let W := twoLabelBobControl U * signedSwapGate * twoLabelBobControl V
  have hV : replicateOnPhysicalOrders (twoLabelBobControl V) ∈ ctx.G := by
    rw [← hConj]
    exact ctx.hG_mul _ (ctx.hG_mul _ hD _ hR) _ (ctx.hG_adj _ hD)
  have hW : replicateOnPhysicalOrders W ∈ ctx.G := by
    simp only [W,replicateOnPhysicalOrders_mul]
    exact ctx.hG_mul _ (ctx.hG_mul _ hLeft _ hg) _ hV
  have hZ := ctx_matter_readout_offlabel_zero_of_visible_zero ctx H hk _ hW x y
    (fun e => hxy (congrArg Prod.fst e)) hEdge
    (replicateOnPhysicalOrders_cross_zero W ctx.ω.matrix x y hxy)
    (0,0) (0,1) (by decide)
  rw [replicateOnPhysicalOrders_readout,hω] at hZ
  let Q := V 0 * (V 1)ᴴ
  have hEq : U 0 * Q * (U 0)ᴴ = U 1 * Q * (U 1)ᴴ := by
    apply sub_eq_zero.mp
    ext b d
    have he := congrFun (congrFun hZ (0,b)) (1,d)
    change nativeMatterReadout (twoLabelBobControl U * signedSwapGate * twoLabelBobControl V)
      signedSwapSource (Matrix.single (0 : Qubit) 1 1) (0,b) (1,d) = 0 at he
    rw [signed_word_clock_control_readout] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have he := congrArg (fun M : QMat => (U 1)ᴴ * M * U 0) hEq
  change ((U 1)ᴴ * U 0) * Q = Q * ((U 1)ᴴ * U 0)
  calc
    _ = (U 1)ᴴ * (U 0 * Q * (U 0)ᴴ) * U 0 := by
      simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
    _ = (U 1)ᴴ * (U 1 * Q * (U 1)ᴴ) * U 0 := he
    _ = _ := by
      simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]

end SignedWord

section FactoredGroup

open private diagFactor_apply from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

omit [Nonempty B] in
/-- Removing the left mediator unitary from a factored product compares
each intermediate matter block with the product's input control. -/
theorem factored_product_control
    (V₁ V₂ V₃ : BusMat B) (U₁ U₂ U₃ : Label B → QMat)
    (hV₂ : V₂ᴴ * V₂ = 1) (hU₁ : ∀ i, U₁ i * (U₁ i)ᴴ = 1)
    (hMul : (((1 : QMat) ⊗ₖ V₂) * diagControlledA U₂) *
      (((1 : QMat) ⊗ₖ V₁) * diagControlledA U₁) =
      ((1 : QMat) ⊗ₖ V₃) * diagControlledA U₃)
    (k i : Label B) :
    V₁ k i • U₂ k = (V₂ᴴ * V₃) k i • (U₃ i * (U₁ i)ᴴ) := by
  have hLeft : (((1 : QMat) ⊗ₖ V₂ᴴ) * ((1 : QMat) ⊗ₖ V₂)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hV₂, Matrix.one_mul, Matrix.one_kronecker_one]
  have h := congrArg (fun M : SiteGate B => ((1 : QMat) ⊗ₖ V₂ᴴ) * M) hMul
  have hEq : diagControlledA U₂ * (((1 : QMat) ⊗ₖ V₁) * diagControlledA U₁) =
      ((1 : QMat) ⊗ₖ (V₂ᴴ * V₃)) * diagControlledA U₃ := by
    simpa only [← Matrix.mul_assoc, hLeft, Matrix.one_mul, ← Matrix.mul_kronecker_mul] using h
  have hBlock : V₁ k i • (U₂ k * U₁ i) = (V₂ᴴ * V₃) k i • U₃ i := by
    ext a b
    have he := congrFun (congrFun hEq (a,k)) (b,i)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, diagFactor_apply] at he
    simp only [diagControlledA, diagFactor_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at he
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum,
      mul_left_comm, mul_assoc] using he
  simpa only [Matrix.smul_mul, Matrix.mul_assoc, hU₁, Matrix.mul_one] using
    congrArg (fun M : QMat => M * (U₁ i)ᴴ) hBlock

/-- In a fully factored Site-B subgroup, an intermediate destination
with nonzero weight has the left letter's control proportional to the
control of the product with the right letter's control removed. -/
theorem ctx_factored_siteB_group_control
    (ctx : QuantumContext B)
    (hFact : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → ∃ (V : BusMat B) (U : Label B → QMat),
      Vᴴ * V = 1 ∧ (∀ i, U i * (U i)ᴴ = 1) ∧
      h = ((1 : QMat) ⊗ₖ V) * diagControlledA U)
    (V₁ V₂ : BusMat B) (U₁ U₂ : Label B → QMat)
    (hV₂ : V₂ᴴ * V₂ = 1) (hU₁ : ∀ i, U₁ i * (U₁ i)ᴴ = 1)
    (h₁ : localLiftB (((1 : QMat) ⊗ₖ V₁) * diagControlledA U₁) ∈ ctx.G)
    (h₂ : localLiftB (((1 : QMat) ⊗ₖ V₂) * diagControlledA U₂) ∈ ctx.G) :
    ∃ (V₃ : BusMat B) (U₃ : Label B → QMat),
      localLiftB (((1 : QMat) ⊗ₖ V₃) * diagControlledA U₃) ∈ ctx.G ∧
      V₃ᴴ * V₃ = 1 ∧ (∀ i, U₃ i * (U₃ i)ᴴ = 1) ∧
      ∀ k i, V₁ k i • U₂ k = (V₂ᴴ * V₃) k i • (U₃ i * (U₁ i)ᴴ) := by
  let P := (((1 : QMat) ⊗ₖ V₂) * diagControlledA U₂) *
    (((1 : QMat) ⊗ₖ V₁) * diagControlledA U₁)
  have hP : localLiftB P ∈ ctx.G := by
    dsimp only [P]
    rw [← HeadlineShadowGQFTExclusion.localLiftB_mul]
    exact ctx.hG_mul _ h₂ _ h₁
  obtain ⟨V₃, U₃, hV₃, hU₃, he⟩ := hFact P hP
  exact ⟨V₃, U₃, he ▸ hP, hV₃, hU₃,
    factored_product_control V₁ V₂ V₃ U₁ U₂ U₃ hV₂ hU₁ he⟩

omit [Nonempty B] in
private theorem proportional_of_common_factor (A B C : QMat) (x y u v : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0)
    (hA : x • A = u • C) (hBC : y • B = v • C) :
    ∃ z : ℂ, A = z • B := by
  have hv : v ≠ 0 := by
    intro he
    rw [he, zero_smul] at hBC
    exact hB ((smul_eq_zero.mp hBC).resolve_left hy)
  refine ⟨(x⁻¹ * u) * (v⁻¹ * y), ?_⟩
  have hA' : A = (x⁻¹ * u) • C := by
    simpa only [smul_smul, inv_mul_cancel₀ hx, one_smul] using
      congrArg (fun M : QMat => x⁻¹ • M) hA
  have hC : C = (v⁻¹ * y) • B := by
    simpa only [smul_smul, inv_mul_cancel₀ hv, one_smul] using
      congrArg (fun M : QMat => v⁻¹ • M) hBC.symm
  rw [hA', hC, smul_smul]

/-- Two labels mixed in the same mediator column of a Site-B letter
have proportional controls in every member of the fully factored group. -/
theorem ctx_factored_siteB_group_proportional
    (ctx : QuantumContext B)
    (hFact : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → ∃ (V : BusMat B) (U : Label B → QMat),
      Vᴴ * V = 1 ∧ (∀ i, U i * (U i)ᴴ = 1) ∧
      h = ((1 : QMat) ⊗ₖ V) * diagControlledA U)
    (V₁ V₂ : BusMat B) (U₁ U₂ : Label B → QMat)
    (hV₂ : V₂ᴴ * V₂ = 1) (hU₁ : ∀ i, U₁ i * (U₁ i)ᴴ = 1)
    (h₁ : localLiftB (((1 : QMat) ⊗ₖ V₁) * diagControlledA U₁) ∈ ctx.G)
    (h₂ : localLiftB (((1 : QMat) ⊗ₖ V₂) * diagControlledA U₂) ∈ ctx.G)
    (k l i : Label B) (hk : V₁ k i ≠ 0) (hl : V₁ l i ≠ 0) (hUl : U₂ l ≠ 0) :
    ∃ z : ℂ, U₂ k = z • U₂ l := by
  obtain ⟨V₃, U₃, _, _, _, he⟩ :=
    ctx_factored_siteB_group_control ctx hFact V₁ V₂ U₁ U₂ hV₂ hU₁ h₁ h₂
  exact proportional_of_common_factor _ _ _ _ _ _ _ hk hl hUl (he k i) (he l i)

/-- Every unitary factorization of an admitted Site-B letter gives
proportional controls at these two labels. -/
def BobControlEquivalent (ctx : QuantumContext B) (i j : Label B) : Prop :=
  ∀ (V : BusMat B) (U : Label B → QMat), Vᴴ * V = 1 →
    (∀ t, U t * (U t)ᴴ = 1) →
    localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ∈ ctx.G →
    ∃ z : ℂ, U i = z • U j

/-- All destinations of an entire input control class are in one
output class. Apply the same result to the inverse to obtain the
reverse implication on supported destinations. -/
theorem ctx_factored_siteB_group_routes_equivalent
    (ctx : QuantumContext B)
    (hFact : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → ∃ (V : BusMat B) (U : Label B → QMat),
      Vᴴ * V = 1 ∧ (∀ i, U i * (U i)ᴴ = 1) ∧
      h = ((1 : QMat) ⊗ₖ V) * diagControlledA U)
    (V₁ : BusMat B) (U₁ : Label B → QMat)
    (hV₁ : V₁ᴴ * V₁ = 1) (hU₁ : ∀ i, U₁ i * (U₁ i)ᴴ = 1)
    (h₁ : localLiftB (((1 : QMat) ⊗ₖ V₁) * diagControlledA U₁) ∈ ctx.G)
    (i j k l : Label B) (hij : BobControlEquivalent ctx i j)
    (hk : V₁ k i ≠ 0) (hl : V₁ l j ≠ 0) :
    BobControlEquivalent ctx k l := by
  intro V₂ U₂ hV₂ hU₂ h₂
  obtain ⟨V₃,U₃,h₃,hV₃,hU₃,he⟩ :=
    ctx_factored_siteB_group_control ctx hFact V₁ V₂ U₁ U₂ hV₂ hU₁ h₁ h₂
  obtain ⟨a,ha⟩ := hij V₁ U₁ hV₁ hU₁ h₁
  obtain ⟨z,hz⟩ := hij V₃ U₃ hV₃ hU₃ h₃
  have hRel : U₃ i * (U₁ i)ᴴ = (z * star a) • (U₃ j * (U₁ j)ᴴ) := by
    rw [hz, ha, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hFirst := he k i
  rw [hRel, smul_smul] at hFirst
  have hNe : U₂ l ≠ 0 := by
    intro h
    have hUnit := hU₂ l
    rw [h, Matrix.zero_mul] at hUnit
    exact zero_ne_one hUnit
  exact proportional_of_common_factor _ _ _ _ _ _ _ hk hl hNe hFirst (he l j)

end FactoredGroup

section BlockMonomial

open private siteCutLayout siteCutTensor_mul siteCut_output_sep
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

variable {S : Type} [Fintype S] [DecidableEq S]

private def bobClassProjector (block : Label B → S) (c : S) : Gate B :=
  Matrix.diagonal fun p => if block p.2 = c then 1 else 0

omit [Fintype B] [Nonempty B] [Fintype S] in
private theorem bobClassProjector_tensor (block : Label B → S) (c : S) :
    bobClassProjector block c = (1 : CMatrix Path Path) ⊗ₖ componentProj block c := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q <;> by_cases hi : i = j <;>
    simp [bobClassProjector, componentProj, Matrix.kroneckerMap_apply, hp, hi]

omit [Nonempty B] [Fintype S] in
private theorem bob_word_blocks (block : Label B → S) (word : List (LocalLetter B))
    (σ : LocalLetter B → Equiv.Perm S)
    (hRoute : ∀ l ∈ word, ∀ p q : Whole (Label B), block p.2 ≠ σ l (block q.2) →
      l.toMatrix p q = 0)
    (hBob : ∀ h, LocalLetter.siteB h ∈ word → ∀ c, ∃ (U : QMat) (V : BusMat B),
      h * ((1 : QMat) ⊗ₖ componentProj block c) = U ⊗ₖ V) :
    ∃ τ : Equiv.Perm S,
      (∀ p q : Whole (Label B), block p.2 ≠ τ (block q.2) → localCircuit word p q = 0) ∧
      ∀ c, ∃ U V, localCircuit word * bobClassProjector block c = siteCutTensor .b U V := by
  induction word with
  | nil =>
    refine ⟨Equiv.refl S, fun p q h => Matrix.one_apply_ne (fun e => h (e ▸ rfl)), ?_⟩
    intro c
    refine ⟨1, (1 : QMat) ⊗ₖ componentProj block c, ?_⟩
    rw [localCircuit, Matrix.one_mul, bobClassProjector_tensor]
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨d,e⟩,j⟩
    by_cases ha : a = d <;> by_cases hb : b = e <;>
      simp [siteCutTensor, siteCutLayout, agLayout, Matrix.kroneckerMap_apply, ha, hb]
  | cons l tail ih =>
    obtain ⟨τ, hTail, hSplit⟩ := ih
      (fun l' hl' => hRoute l' (List.mem_cons_of_mem _ hl'))
      (fun h hh => hBob h (List.mem_cons_of_mem _ hh))
    have hLetter := hRoute l (List.mem_cons_self ..)
    refine ⟨(σ l).trans τ, ?_, ?_⟩
    · intro p q hpq
      rw [localCircuit, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : block r.2 = σ l (block q.2)
      · rw [hTail p r (by simpa only [hr] using hpq), zero_mul]
      · rw [hLetter r q hr, mul_zero]
    · intro c
      let P := bobClassProjector block c
      let Q := bobClassProjector block (σ l c)
      have hSupport : Q * (l.toMatrix * P) = l.toMatrix * P := by
        ext p q
        change (Q * (l.toMatrix * P)) p q = (l.toMatrix * P) p q
        simp only [Q, P, bobClassProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hq : block q.2 = c
        · by_cases hp : block p.2 = σ l c
          · simp [hq, hp]
          · rw [hLetter p q (by simpa only [hq] using hp)]
            simp
        · simp [hq]
      obtain ⟨U,V,hUV⟩ := hSplit (σ l c)
      have hOne : ∃ A C, l.toMatrix * P = siteCutTensor .b A C := by
        rw [show P = _ from bobClassProjector_tensor block c]
        cases l with
        | siteA g =>
          refine ⟨1, g * ((1 : QMat) ⊗ₖ componentProj block c), ?_⟩
          have hProj : localLiftA ((1 : QMat) ⊗ₖ componentProj block c) =
              (1 : CMatrix Path Path) ⊗ₖ componentProj block c := by
            simpa only [Matrix.one_kronecker_one] using
              localLiftA_kronecker (1 : QMat) (componentProj block c)
          rw [← hProj, LocalLetter.toMatrix,
            HeadlineShadowGQFTExclusion.localLiftA_mul]
          rfl
        | siteB h =>
          obtain ⟨A,C,hAC⟩ := hBob h (List.mem_cons_self ..) c
          refine ⟨A, (1 : QMat) ⊗ₖ C, ?_⟩
          have hProj : localLiftB ((1 : QMat) ⊗ₖ componentProj block c) =
              (1 : CMatrix Path Path) ⊗ₖ componentProj block c := by
            simpa only [Matrix.one_kronecker_one] using
              localLiftB_kronecker (1 : QMat) (componentProj block c)
          rw [← hProj, LocalLetter.toMatrix,
            HeadlineShadowGQFTExclusion.localLiftB_mul, hAC, localLiftB_kronecker]
          ext ⟨⟨a,b⟩,i⟩ ⟨⟨d,e⟩,j⟩
          simp only [siteCutTensor, siteCutLayout, agLayout, Matrix.submatrix_apply,
            Equiv.coe_fn_mk, Matrix.kroneckerMap_apply]
          ring
      obtain ⟨A,C,hAC⟩ := hOne
      refine ⟨U * A, V * C, ?_⟩
      calc
        _ = localCircuit tail * (l.toMatrix * P) := Matrix.mul_assoc _ _ _
        _ = (localCircuit tail * Q) * (l.toMatrix * P) := by
          rw [Matrix.mul_assoc, hSupport]
        _ = _ := by rw [hUV, hAC, siteCutTensor_mul]

omit [Nonempty B] in
private theorem bob_class_pinch
    (block : Label B → S) (τ : Equiv.Perm S) (W : Gate B)
    (hRoute : ∀ p q : Whole (Label B), block p.2 ≠ τ (block q.2) → W p q = 0)
    (ω : CMatrix Path Path) (ρ : BusMat B) :
    nativeMatterReadout W ω ρ = ∑ c, nativeMatterReadout W ω (componentBlock block c ρ) := by
  simp only [nativeMatterReadout]
  rw [← HeadlineShadowGQuantumB2R3.partialTraceRight_sum]
  simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hSum : (∑ c, ω ⊗ₖ componentBlock block c ρ) = ω ⊗ₖ componentPinch block ρ := by
    ext ⟨p,i⟩ ⟨q,j⟩
    simp [componentPinch, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [hSum]
  ext p q
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : block k = τ (block x.2)
  · congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : block k = τ (block y.2)
    · rw [componentPinch_apply, if_pos (τ.injective (hy.symm.trans hx))]
    · rw [hRoute (p,k) y hy, zero_mul, zero_mul]
  · rw [hRoute (q,k) x hx, star_zero, mul_zero, mul_zero]

omit [Nonempty B] in
/-- Each letter may permute the mediator classes. On each input class,
a Site-B letter acts as one Bob matrix times a mediator matrix. Alice
letters may act arbitrarily within the routed class. -/
theorem bob_blockMonomial_word_sep
    (block : Label B → S) (word : List (LocalLetter B)) (σ : LocalLetter B → Equiv.Perm S)
    (hRoute : ∀ l ∈ word, ∀ p q : Whole (Label B), block p.2 ≠ σ l (block q.2) →
      l.toMatrix p q = 0)
    (hBob : ∀ h, LocalLetter.siteB h ∈ word → ∀ c, ∃ (U : QMat) (V : BusMat B),
      h * ((1 : QMat) ⊗ₖ componentProj block c) = U ⊗ₖ V)
    (ω : CMatrix Path Path) (hω : Classification.SeparableMatrix ω)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (localCircuit word) ω ρ) := by
  obtain ⟨τ,hTrack,hSplit⟩ := bob_word_blocks block word σ hRoute hBob
  rw [bob_class_pinch block τ _ hTrack]
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun c _ => ?_
  obtain ⟨U,V,hUV⟩ := hSplit c
  have hIn : ω ⊗ₖ componentBlock block c ρ =
      bobClassProjector block c * (ω ⊗ₖ ρ) * (bobClassProjector block c)ᴴ := by
    rw [bobClassProjector_tensor, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rfl
  let W := localCircuit word
  let P := bobClassProjector block c
  have hConj : W * (P * (ω ⊗ₖ ρ) * Pᴴ) * Wᴴ =
      (W * P) * (ω ⊗ₖ ρ) * (W * P)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [nativeMatterReadout, hIn, hConj, hUV]
  exact siteCut_output_sep .b U V ω hω ρ hρ

/-- The classwise spectator cut gives PPT for the realized terminal. -/
theorem bob_blockMonomial_word_ppt
    (ctx : QuantumContext B) (block : Label B → S)
    (word : List (LocalLetter B)) (σ : LocalLetter B → Equiv.Perm S)
    (hT : localCircuit word = ctx.T)
    (hRoute : ∀ l ∈ word, ∀ p q : Whole (Label B), block p.2 ≠ σ l (block q.2) →
      l.toMatrix p q = 0)
    (hBob : ∀ h, LocalLetter.siteB h ∈ word → ∀ c, ∃ (U : QMat) (V : BusMat B),
      h * ((1 : QMat) ⊗ₖ componentProj block c) = U ⊗ₖ V)
    (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  rw [terminalMatter, ← hT]
  exact isPSDProductSum_ppt
    (bob_blockMonomial_word_sep block word σ hRoute hBob ctx.ω.matrix ctx.hSep
      ρ.matrix ρ.positive)

/-- The PPT readout of a classwise spectator cut excludes the positive
entanglement threshold whenever it is the model's native output. -/
theorem bob_blockMonomial_word_not_gie
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B) (block : Label B → S)
    (word : List (LocalLetter B)) (σ : LocalLetter B → Equiv.Perm S)
    (hT : localCircuit word = ctx.T)
    (hRoute : ∀ l ∈ word, ∀ p q : Whole (Label B), block p.2 ≠ σ l (block q.2) →
      l.toMatrix p q = 0)
    (hBob : ∀ h, LocalLetter.siteB h ∈ word → ∀ c, ∃ (U : QMat) (V : BusMat B),
      h * ((1 : QMat) ⊗ₖ componentProj block c) = U ⊗ₖ V)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact bob_blockMonomial_word_ppt ctx block word σ hT hRoute hBob ρ

end BlockMonomial

section IIWitness

private abbrev IIIndex := Whole Qubit
private abbrev IIRat := Matrix IIIndex IIIndex ℚ

private def iiX : Matrix Qubit Qubit ℚ := !![0,1;1,0]
private def iiZ : Matrix Qubit Qubit ℚ := !![1,0;0,-1]
private def iiJ : Matrix Qubit Qubit ℚ := !![0,1;-1,0]
private def iiP : Matrix Qubit Qubit ℚ := !![4/5,3/5;3/5,-4/5]

private def iiSourceRat : Matrix Path Path ℚ :=
  (1/4 : ℚ) • (1 + iiP ⊗ₖ iiP)

private def iiGateRat (l : Fin 3) : IIRat := fun p q =>
  if l = 0 then
    (if p.2 = 0 then
      (if q.2 = 0 then (3/5 : ℚ) • (1 : Matrix Qubit Qubit ℚ)
        else (2/5 : ℚ) • (1 - iiJ))
    else
      (if q.2 = 0 then (4/5 : ℚ) • (1 + iiJ)
        else (-3/5 : ℚ) • (1 : Matrix Qubit Qubit ℚ))) p.1.1 q.1.1 *
    (1 : Matrix Qubit Qubit ℚ) p.1.2 q.1.2
  else if p.2 = q.2 then
    (if l = 1 then (1 : Matrix Qubit Qubit ℚ) else
      if p.2 = 0 then iiX else iiZ) p.1.1 q.1.1 *
    (if p.2 = 0 then iiX else iiZ) p.1.2 q.1.2
  else 0

private def iiReadRat (T : IIRat) : Matrix Path Path ℚ :=
  fun p q => 2 * T (p,0) (q,0) + T (p,1) (q,1)

private def iiPTDefect (R : Matrix Path Path ℚ) : ℚ :=
  R (0,0) (1,1) - R (0,1) (1,0)

-- For a symmetric matter output, the trace against J ⊗ J detects its
-- only possible partial-transpose defect. The mediator weights undo the
-- diagonal similarity used for the rational calculations.
private def iiObs : IIRat :=
  (iiJ ⊗ₖ iiJ) ⊗ₖ Matrix.diagonal (fun t : Qubit => if t = 0 then 2 else 1)

private theorem ii_gate_involutions : ∀ (l : Fin 3) (i j : IIIndex),
    (iiGateRat l * iiGateRat l) i j = (1 : IIRat) i j := by decide +kernel

private theorem ii_obs_sign : ∀ (l : Fin 3) (i j : IIIndex),
    ((iiGateRat l)ᵀ * iiObs * iiGateRat l) i j =
      (if l = 1 then (-1 : ℚ) else 1) * iiObs i j := by decide +kernel

private def iiSeed (t : Fin 4) : Matrix Qubit Qubit ℚ :=
  match t with
  | 0 => Matrix.single 0 0 1
  | 1 => Matrix.single 1 1 1
  | 2 => Matrix.single 0 1 1 + Matrix.single 1 0 1
  | 3 => Matrix.single 0 1 1 - Matrix.single 1 0 1

private def iiInitialRat (t : Fin 4) : IIRat := iiSourceRat ⊗ₖ iiSeed t

private theorem ii_initial_trace : ∀ t : Fin 4, (iiObs * iiInitialRat t).trace = 0 := by
  decide +kernel

private theorem ii_initial_symmetric : ∀ (t : Fin 3) (i j : IIIndex),
    iiInitialRat t.castSucc i j = iiInitialRat t.castSucc j i := by decide +kernel

private theorem ii_defect_trace (T : IIRat) (hsym : Tᵀ = T) :
    (iiObs * T).trace = 2 * iiPTDefect (iiReadRat T) := by
  have h (i j : IIIndex) : T j i = T i j := congrFun (congrFun hsym i) j
  simp only [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [iiObs, iiJ, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, iiPTDefect, iiReadRat]
  rw [h ((0,0),0) ((1,1),0), h ((0,0),1) ((1,1),1),
    h ((0,1),0) ((1,0),0), h ((0,1),1) ((1,0),1)]
  ring

private theorem ii_read_pt_of_sym (T : IIRat) (hsym : Tᵀ = T)
    (hzero : iiPTDefect (iiReadRat T) = 0) :
    ∀ a b c d : Qubit, iiReadRat T (a,d) (c,b) = iiReadRat T (a,b) (c,d) := by
  have ht (i j : Path) : iiReadRat T j i = iiReadRat T i j := by
    have h₀ : T (j,0) (i,0) = T (i,0) (j,0) := congrFun (congrFun hsym (i,0)) (j,0)
    have h₁ : T (j,1) (i,1) = T (i,1) (j,1) := congrFun (congrFun hsym (i,1)) (j,1)
    simp [iiReadRat, h₀,h₁]
  have h₀ : iiReadRat T (0,0) (1,1) = iiReadRat T (0,1) (1,0) := sub_eq_zero.mp hzero
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | rfl
    | exact ht _ _
    | exact h₀
    | exact h₀.symm
    | exact (ht (0,0) (1,1)).trans (h₀.trans (ht (0,1) (1,0)).symm)
    | exact (ht (0,1) (1,0)).trans (h₀.symm.trans (ht (0,0) (1,1)).symm)

private def iiWordRat (w : List (Fin 3)) : IIRat := (w.map iiGateRat).foldr (· * ·) 1

private theorem ii_trace_invariant (w : List (Fin 3)) (T : IIRat)
    (hT : (iiObs * T).trace = 0) :
    (iiObs * (iiWordRat w * T * (iiWordRat w)ᵀ)).trace = 0 := by
  induction w with
  | nil => simpa [iiWordRat] using hT
  | cons l w ih =>
    have he := Matrix.ext (ii_obs_sign l)
    change (iiObs * ((iiGateRat l * iiWordRat w) * T *
      (iiGateRat l * iiWordRat w)ᵀ)).trace = 0
    rw [Matrix.transpose_mul]
    let A := iiWordRat w * T * (iiWordRat w)ᵀ
    have hObs : (iiGateRat l)ᵀ * iiObs * iiGateRat l =
        (if l = 1 then (-1 : ℚ) else 1) • iiObs := he
    calc
      _ = ((iiObs * iiGateRat l * A) * (iiGateRat l)ᵀ).trace := by
        simp only [A, Matrix.mul_assoc]
      _ = ((iiGateRat l)ᵀ * (iiObs * iiGateRat l * A)).trace := Matrix.trace_mul_comm _ _
      _ = (((iiGateRat l)ᵀ * iiObs * iiGateRat l) * A).trace := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hObs, Matrix.smul_mul, Matrix.trace_smul, show (iiObs * A).trace = 0 from ih,
        smul_zero]

private def iiConjRat (W T : IIRat) : IIRat := W * T * Wᵀ

private def iiIndexNumber (i : IIIndex) : ℕ :=
  4 * i.2.val + 2 * i.1.1.val + i.1.2.val

/-- Row-reduced basis for the signed orbit of the skew mediator seed.
The indices flatten entries in mediator, Alice, Bob order. -/
private def iiSkewSupport : Fin 8 → List (ℕ × ℚ)
  | 0 => [(1,1), (8,-1), (14,7/12), (15,28/27), (19,1), (20,-28/27), (21,7/12), (26,-1), (34,28/27), (37,-2), (42,-7/12), (44,2), (49,-7/12), (55,-2), (57,-28/27), (62,2)]
  | 1 => [(2,1), (11,1), (14,7/12), (15,-28/27), (16,-1), (20,28/27), (21,7/12), (25,-1), (34,-28/27), (38,-2), (42,-7/12), (47,-2), (49,-7/12), (52,2), (57,28/27), (61,2)]
  | 2 => [(4,1), (14,9/16), (21,9/16), (31,1), (32,-1), (42,-9/16), (49,-9/16), (59,-1)]
  | 3 => [(5,1), (15,-16/9), (20,16/9), (30,-1), (34,-16/9), (40,-1), (51,1), (57,16/9)]
  | 4 => [(6,1), (15,16/9), (20,-16/9), (29,-1), (34,16/9), (43,1), (48,-1), (57,-16/9)]
  | 5 => [(7,1), (14,-9/16), (21,-9/16), (28,1), (35,-1), (42,9/16), (49,9/16), (56,-1)]
  | 6 => [(12,1), (15,-1), (20,1), (23,-1), (33,-1), (34,-1), (57,1), (58,1)]
  | 7 => [(13,1), (14,-1), (21,-1), (22,1), (41,-1), (42,1), (49,1), (50,-1)]

private def iiSkewBasis (t : Fin 8) : IIRat := fun i j =>
  ((iiSkewSupport t).lookup (8 * iiIndexNumber i + iiIndexNumber j)).getD 0

private def iiSkewSeedCoefficients : Fin 8 → ℚ :=
  ![0,0,41/100,3/25,3/25,9/100,3/25,9/100]

private def iiSkewCoefficients (l : Fin 3) (t : Fin 8) : Fin 8 → ℚ :=
  (match l with
  | 0 => !![-7/50,56/225,224/675,86/75,224/675,-86/75,-86/75,224/675;
    7/50,-119/225,424/675,14/75,424/675,-14/75,-14/75,424/675;
    27/200,6/25,-17/25,9/50,8/25,-9/50,-9/50,8/25;
    6/25,-32/75,-128/225,-17/25,-128/225,-8/25,-8/25,-128/225;
    0,2/3,8/9,0,-1/9,0,0,8/9;
    -3/8,0,0,-1/2,0,-1/2,1/2,0;
    -6/25,-6/25,-8/25,-8/25,-8/25,8/25,-17/25,-8/25;
    -6/25,6/25,8/25,-8/25,8/25,8/25,8/25,-17/25]
  | 1 => !![-1,0,0,0,7/12,-28/27,0,0;
    0,1,0,0,7/12,28/27,0,0;
    0,0,0,0,9/16,0,1,0;
    0,0,0,0,0,16/9,0,-1;
    0,0,0,0,0,-16/9,0,0;
    0,0,0,0,-9/16,0,0,0;
    0,0,1,0,0,1,0,0;
    0,0,0,-1,-1,0,0,0]
  | 2 => !![-1,0,0,0,0,0,-28/27,-7/12;
    0,-1,0,0,0,0,28/27,-7/12;
    0,0,0,0,0,1,0,-9/16;
    0,0,0,0,1,0,16/9,0;
    0,0,0,1,0,0,-16/9,0;
    0,0,1,0,0,0,0,9/16;
    0,0,0,0,0,0,1,0;
    0,0,0,0,0,0,0,1] : Matrix (Fin 8) (Fin 8) ℚ) t

private theorem ii_skew_initial : ∀ i j : IIIndex, iiInitialRat 3 i j =
    ∑ k : Fin 8, iiSkewSeedCoefficients k * iiSkewBasis k i j := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem ii_skew_closed : ∀ (l : Fin 3) (t : Fin 8) (i j : IIIndex),
    iiConjRat (iiGateRat l) (iiSkewBasis t) i j =
      ∑ k : Fin 8, iiSkewCoefficients l t k * iiSkewBasis k i j := by
  intro l t
  fin_cases l <;> fin_cases t <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem ii_skew_read_zero : ∀ (t : Fin 8) (p q : Path),
    iiReadRat (iiSkewBasis t) p q = 0 := by decide +kernel

private theorem ii_conj_skew_span (w : List (Fin 3)) :
    ∃ c : Fin 8 → ℚ, iiConjRat (iiWordRat w) (iiInitialRat 3) =
      ∑ t : Fin 8, c t • iiSkewBasis t := by
  induction w with
  | nil =>
    use iiSkewSeedCoefficients
    ext i j
    simpa only [iiConjRat, iiWordRat, List.map_nil, List.foldr_nil, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      using ii_skew_initial i j
  | cons l w ih =>
    obtain ⟨c,hc⟩ := ih
    use fun k => ∑ t : Fin 8, c t * iiSkewCoefficients l t k
    have hGate (t : Fin 8) :
        iiConjRat (iiGateRat l) (iiSkewBasis t) =
          ∑ k : Fin 8, iiSkewCoefficients l t k • iiSkewBasis k := by
      ext i j
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using ii_skew_closed l t i j
    calc
      _ = iiGateRat l * (iiConjRat (iiWordRat w) (iiInitialRat 3)) * (iiGateRat l)ᵀ := by
        simp only [iiConjRat, iiWordRat, List.map_cons, List.foldr_cons, Matrix.transpose_mul,
          Matrix.mul_assoc]
      _ = ∑ t : Fin 8, c t • iiConjRat (iiGateRat l) (iiSkewBasis t) := by
        rw [hc]
        simp only [iiConjRat, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
        simp only [hGate, Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm

private theorem ii_rat_all_pt (w : List (Fin 3)) (t : Fin 4) (a b c d : Qubit) :
    let R := iiReadRat (iiConjRat (iiWordRat w) (iiInitialRat t))
    R (a,d) (c,b) = R (a,b) (c,d) := by
  by_cases ht : (t : ℕ) < 3
  · let j : Fin 3 := ⟨t, ht⟩
    have hj : j.castSucc = t := Fin.ext rfl
    have hs : (iiInitialRat t)ᵀ = iiInitialRat t := by
      ext i k
      rw [← hj]
      exact ii_initial_symmetric j k i
    have hT (M : IIRat) : (iiConjRat M (iiInitialRat t))ᵀ = iiConjRat M (iiInitialRat t) := by
      simp only [iiConjRat, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
    apply ii_read_pt_of_sym _ (hT _)
    have hzero := ii_trace_invariant w (iiInitialRat t) (ii_initial_trace t)
    change (iiObs * iiConjRat (iiWordRat w) (iiInitialRat t)).trace = 0 at hzero
    rw [ii_defect_trace _ (hT _)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  · have he : t = 3 := Fin.ext (by change t.val = 3; omega)
    subst t
    obtain ⟨x,hx⟩ := ii_conj_skew_span w
    have hzero (p q : Path) : iiReadRat (iiConjRat (iiWordRat w) (iiInitialRat 3)) p q = 0 := by
      rw [hx]
      simp only [iiReadRat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ => by
        rw [mul_left_comm, ← mul_add, show 2 * iiSkewBasis k (p,0) (q,0) +
          iiSkewBasis k (p,1) (q,1) = 0 from ii_skew_read_zero k p q, mul_zero]
    exact (hzero _ _).trans (hzero _ _).symm

private abbrev IIGate := CMatrix IIIndex IIIndex
private abbrev IIQMat := CMatrix Qubit Qubit
private abbrev IIMatter := CMatrix Path Path

private def iiCast {I J : Type} (R : Matrix I J ℚ) : CMatrix I J :=
  R.map (Rat.castHom ℂ)

private theorem ii_cast_adjoint {I J : Type} (R : Matrix I J ℚ) :
    (iiCast R)ᴴ = iiCast Rᵀ := by
  ext i j
  simp [iiCast]

/-- The balanced II witness preparation is (I + P ⊗ P) / 4,
where P = (3 X + 4 Z) / 5. -/
def iiGaugeWitnessSource : CMatrix Path Path := iiCast iiSourceRat

private theorem ii_witness_source_positive : iiGaugeWitnessSource.PosSemidef := by
  have hrat : iiSourceRat * iiSourceRatᵀ = (1/2 : ℚ) • iiSourceRat :=
    Matrix.ext (show ∀ i j : Path, (iiSourceRat * iiSourceRatᵀ) i j =
      ((1/2 : ℚ) • iiSourceRat) i j by decide +kernel)
  have h : iiGaugeWitnessSource =
      (2 : ℂ) • (iiGaugeWitnessSource * iiGaugeWitnessSourceᴴ) := by
    rw [iiGaugeWitnessSource, ii_cast_adjoint]
    simp only [iiCast, ← Matrix.map_mul, hrat]
    ext i j
    simp [Matrix.smul_apply]
  rw [h]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num)

private def iiDiagonal (z : ℂ) : IIQMat :=
  Matrix.diagonal fun t => if t = 0 then z else 1

private def iiScale (z : ℂ) : IIGate := (1 : IIMatter) ⊗ₖ iiDiagonal z

private theorem ii_scale_adjoint (z : ℂ) (hz : star z = z) :
    (iiScale z)ᴴ = iiScale z := by
  rw [iiScale, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [iiDiagonal, Matrix.conjTranspose_apply, hz, hi]
  · simp [iiDiagonal, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

private def iiSqrtTwo : ℂ := (Real.sqrt 2 : ℝ)

/-- The letters 0, 1, and 2 denote the Alice mixer, the controlled Bob
clock, and the shared clock on the active labels, respectively. The
diagonal similarity returns rational word products to the physical frame. -/
def iiGaugeWitnessWord (word : List (Fin 3)) : CMatrix (Whole Qubit) (Whole Qubit) :=
  iiScale iiSqrtTwo * iiCast (iiWordRat word) * iiScale iiSqrtTwo⁻¹

private def iiWeightedRead (W : IIGate) (X : IIQMat) : IIMatter :=
  fun p q =>
    let Y := W * (iiGaugeWitnessSource ⊗ₖ X) * Wᴴ
    2 * Y (p,0) (q,0) + Y (p,1) (q,1)

private def iiWeightedReadLinear (W : IIGate) : IIQMat →ₗ[ℂ] IIMatter where
  toFun := iiWeightedRead W
  map_add' X Y := by
    change iiWeightedRead W (X + Y) = iiWeightedRead W X + iiWeightedRead W Y
    ext p q
    simp only [iiWeightedRead, Matrix.kronecker_add, Matrix.add_mul,
      Matrix.add_apply, mul_add]
    ring
  map_smul' z X := by
    ext p q
    simp only [iiWeightedRead, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem ii_weighted_read_seed (word : List (Fin 3)) (t : Fin 4) :
    iiWeightedRead (iiCast (iiWordRat word)) (iiCast (iiSeed t)) =
      iiCast (iiReadRat (iiConjRat (iiWordRat word) (iiInitialRat t))) := by
  have hInput : iiGaugeWitnessSource ⊗ₖ iiCast (iiSeed t) = iiCast (iiInitialRat t) := by
    ext i j
    simp [iiInitialRat, iiGaugeWitnessSource, iiCast, Matrix.kroneckerMap_apply]
  ext p q
  change 2 * (iiCast (iiWordRat word) * (iiGaugeWitnessSource ⊗ₖ iiCast (iiSeed t)) *
    (iiCast (iiWordRat word))ᴴ) (p,0) (q,0) +
      (iiCast (iiWordRat word) * (iiGaugeWitnessSource ⊗ₖ iiCast (iiSeed t)) *
        (iiCast (iiWordRat word))ᴴ) (p,1) (q,1) =
      iiCast (iiReadRat (iiConjRat (iiWordRat word) (iiInitialRat t))) p q
  rw [hInput, ii_cast_adjoint]
  simp only [iiCast, ← Matrix.map_mul, Matrix.map_apply, iiReadRat, iiConjRat, map_add, map_mul]
  norm_num

private theorem ii_seed_span (X : IIQMat) :
    X = X 0 0 • iiCast (iiSeed 0) + X 1 1 • iiCast (iiSeed 1) +
      ((X 0 1 + X 1 0) / 2) • iiCast (iiSeed 2) +
      ((X 0 1 - X 1 0) / 2) • iiCast (iiSeed 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iiCast, iiSeed] <;> ring

private theorem ii_weighted_read_pt (word : List (Fin 3)) (X : IIQMat) :
    Classification.partialTranspose (iiWeightedRead (iiCast (iiWordRat word)) X) =
      iiWeightedRead (iiCast (iiWordRat word)) X := by
  let L := iiWeightedReadLinear (iiCast (iiWordRat word))
  change Classification.partialTranspose (L X) = L X
  have hs (t : Fin 4) : Classification.partialTranspose (L (iiCast (iiSeed t))) =
      L (iiCast (iiSeed t)) := by
    change Classification.partialTranspose (iiWeightedRead _ _) = iiWeightedRead _ _
    rw [ii_weighted_read_seed]
    ext ⟨a,b⟩ ⟨c,d⟩
    exact congrArg (Rat.castHom ℂ) (ii_rat_all_pt word t a b c d)
  conv_lhs => arg 1; arg 2; rw [ii_seed_span X]
  conv_rhs => arg 2; rw [ii_seed_span X]
  simp only [map_add, map_smul]
  have hAdd (A B : IIMatter) : Classification.partialTranspose (A+B) =
      Classification.partialTranspose A + Classification.partialTranspose B := rfl
  have hSmul (z : ℂ) (A : IIMatter) : Classification.partialTranspose (z • A) =
      z • Classification.partialTranspose A := rfl
  simp only [hAdd,hSmul,hs]

private theorem ii_witness_readout (word : List (Fin 3)) (ρ : IIQMat) :
    nativeMatterReadout (iiGaugeWitnessWord word) iiGaugeWitnessSource ρ =
      iiWeightedRead (iiCast (iiWordRat word))
        (iiDiagonal iiSqrtTwo⁻¹ * ρ * iiDiagonal iiSqrtTwo⁻¹) := by
  have hReal : star iiSqrtTwo = iiSqrtTwo := by simp [iiSqrtTwo]
  have hSquare : iiSqrtTwo * iiSqrtTwo = 2 := by
    rw [iiSqrtTwo, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  let W := iiCast (iiWordRat word)
  let R := iiScale iiSqrtTwo
  let S := iiScale iiSqrtTwo⁻¹
  have hAdjR : Rᴴ = R := ii_scale_adjoint _ hReal
  have hAdjS : Sᴴ = S := ii_scale_adjoint _ (by rw [star_inv₀, hReal])
  have hIn :
      S * (iiGaugeWitnessSource ⊗ₖ ρ) * S =
        iiGaugeWitnessSource ⊗ₖ (iiDiagonal iiSqrtTwo⁻¹ * ρ * iiDiagonal iiSqrtTwo⁻¹) := by
    dsimp only [S, iiScale]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  let Y := W * (iiGaugeWitnessSource ⊗ₖ
    (iiDiagonal iiSqrtTwo⁻¹ * ρ * iiDiagonal iiSqrtTwo⁻¹)) * Wᴴ
  have hEq : (R * W * S) * (iiGaugeWitnessSource ⊗ₖ ρ) * (R * W * S)ᴴ = R * Y * R := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAdjR,hAdjS]
    dsimp only [Y]
    rw [← hIn]
    simp only [Matrix.mul_assoc]
  have hR : R = Matrix.diagonal (fun p : IIIndex => if p.2 = 0 then iiSqrtTwo else 1) := by
    ext p q
    rcases p with ⟨p,i⟩
    rcases q with ⟨q,j⟩
    by_cases h₀ : p = q <;> by_cases h₁ : i = j <;>
      simp [R, iiScale, iiDiagonal, Matrix.kroneckerMap_apply, h₀,h₁]
  ext p q
  change (∑ m : Qubit, ((R * W * S) * (iiGaugeWitnessSource ⊗ₖ ρ) *
    (R * W * S)ᴴ) (p,m) (q,m)) = 2 * Y (p,0) (q,0) + Y (p,1) (q,1)
  rw [hEq, hR, Fin.sum_univ_two]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, if_true,
    Ne.symm zero_ne_one, if_false, one_mul, mul_one]
  rw [mul_right_comm, hSquare]

/-- Every word in the displayed II witness alphabet has PPT matter
output for every positive preparation of its two active mediator labels. -/
theorem ii_gauge_witness_word_ppt (word : List (Fin 3)) (ρ : CMatrix Qubit Qubit)
    (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (nativeMatterReadout (iiGaugeWitnessWord word) iiGaugeWitnessSource ρ)).PosSemidef := by
  have hEq : Classification.partialTranspose
      (nativeMatterReadout (iiGaugeWitnessWord word) iiGaugeWitnessSource ρ) =
        nativeMatterReadout (iiGaugeWitnessWord word) iiGaugeWitnessSource ρ := by
    rw [ii_witness_readout]
    apply ii_weighted_read_pt
  rw [hEq]
  exact partialTraceRight_positive _
    ((ii_witness_source_positive.kronecker hρ).mul_mul_conjTranspose_same _)

private theorem ii_square_root_square : iiSqrtTwo * iiSqrtTwo = 2 := by
  rw [iiSqrtTwo, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem ii_scale_mul (z w : ℂ) : iiScale z * iiScale w = iiScale (z * w) := by
  simp only [iiScale, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  simp only [iiDiagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext t
  by_cases ht : t = 0 <;> simp [ht]

private theorem ii_scale_one : iiScale 1 = 1 := by
  simp [iiScale, iiDiagonal]

private theorem ii_scale_inverse :
    iiScale iiSqrtTwo⁻¹ * iiScale iiSqrtTwo = 1 ∧
      iiScale iiSqrtTwo * iiScale iiSqrtTwo⁻¹ = 1 := by
  have hn : iiSqrtTwo ≠ 0 := by
    intro h
    have he := ii_square_root_square
    rw [h, zero_mul] at he
    norm_num at he
  simp only [ii_scale_mul, inv_mul_cancel₀ hn, mul_inv_cancel₀ hn, ii_scale_one, and_self]

private theorem ii_witness_word_cons (l : Fin 3) (word : List (Fin 3)) :
    iiGaugeWitnessWord (l :: word) =
      iiGaugeWitnessWord [l] * iiGaugeWitnessWord word := by
  have hInner :
      iiCast (iiWordRat (l :: word)) = iiCast (iiGateRat l) * iiCast (iiWordRat word) := by
    change iiCast (iiGateRat l * iiWordRat word) = _
    exact Matrix.map_mul
  have hs : iiWordRat [l] = iiGateRat l := by simp [iiWordRat]
  rw [iiGaugeWitnessWord, hInner, iiGaugeWitnessWord, iiGaugeWitnessWord, hs]
  let r := iiScale iiSqrtTwo
  let s := iiScale iiSqrtTwo⁻¹
  let L := iiCast (iiGateRat l)
  let W := iiCast (iiWordRat word)
  change r * (L * W) * s = (r * L * s) * (r * W * s)
  have hCancel : s * r = 1 := ii_scale_inverse.1
  calc
    _ = (r * L) * (s * r) * W * s := by
      rw [hCancel, Matrix.mul_one, Matrix.mul_assoc r L W]
    _ = _ := by simp only [Matrix.mul_assoc]

private def iiMetric : IIRat :=
  (1 : Matrix Path Path ℚ) ⊗ₖ Matrix.diagonal (fun t : Qubit => if t = 0 then 2 else 1)

private theorem ii_gate_metric : ∀ (l : Fin 3) (i j : IIIndex),
    ((iiGateRat l)ᵀ * iiMetric) i j = (iiMetric * iiGateRat l) i j := by decide +kernel

private theorem ii_cast_metric : iiCast iiMetric = iiScale iiSqrtTwo * iiScale iiSqrtTwo := by
  rw [ii_scale_mul, ii_square_root_square]
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h₀ : p = q <;> fin_cases i <;> fin_cases j <;>
    norm_num [iiCast, iiMetric, iiScale, iiDiagonal, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, h₀]

private theorem ii_gate_unitary (l : Fin 3) :
    (iiGaugeWitnessWord [l])ᴴ * iiGaugeWitnessWord [l] = 1 := by
  let r := iiScale iiSqrtTwo
  let s := iiScale iiSqrtTwo⁻¹
  let L := iiCast (iiGateRat l)
  have hCancel₁ : s * r = 1 := ii_scale_inverse.1
  have hCancel₂ : r * s = 1 := ii_scale_inverse.2
  have hAdj : star iiSqrtTwo = iiSqrtTwo := by simp [iiSqrtTwo]
  have hr : rᴴ = r := ii_scale_adjoint _ hAdj
  have hs : sᴴ = s := ii_scale_adjoint _ (by rw [star_inv₀, hAdj])
  have hSq : L * L = 1 := by
    change iiCast (iiGateRat l) * iiCast (iiGateRat l) = 1
    rw [show iiCast (iiGateRat l) * iiCast (iiGateRat l) =
        iiCast (iiGateRat l * iiGateRat l) from Matrix.map_mul.symm,
      Matrix.ext (ii_gate_involutions l)]
    simp [iiCast]
  have hMetric : Lᴴ * (r * r) = (r * r) * L := by
    have he := congrArg iiCast (Matrix.ext (ii_gate_metric l))
    rw [show iiCast ((iiGateRat l)ᵀ * iiMetric) = (iiCast (iiGateRat l))ᴴ * iiCast iiMetric by
          rw [ii_cast_adjoint]; exact Matrix.map_mul,
        show iiCast (iiMetric * iiGateRat l) = iiCast iiMetric * iiCast (iiGateRat l) from
          Matrix.map_mul, ii_cast_metric] at he
    exact he
  have hWord : iiGaugeWitnessWord [l] = r * L * s := by
    simp [iiGaugeWitnessWord, iiWordRat, r,s,L]
  rw [hWord, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hr, hs]
  calc
    _ = s * (Lᴴ * (r * r)) * L * s := by simp only [Matrix.mul_assoc]
    _ = s * r * r * (L * L) * s := by rw [hMetric]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hCancel₁, hSq, Matrix.one_mul, Matrix.mul_one, hCancel₂]

private theorem ii_word_unitary (word : List (Fin 3)) :
    (iiGaugeWitnessWord word)ᴴ * iiGaugeWitnessWord word = 1 := by
  induction word with
  | nil =>
    have he : iiGaugeWitnessWord [] = 1 := by
      simpa [iiGaugeWitnessWord, iiWordRat, iiCast] using ii_scale_inverse.2
    simp [he]
  | cons l word ih =>
    rw [ii_witness_word_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (iiGaugeWitnessWord [l])ᴴ, ii_gate_unitary, Matrix.one_mul]
    exact ih

/-- Each generator is its own adjoint, so the word quantifier
covers the signed alphabet of the witness. -/
theorem ii_gauge_witness_letter_adjoint (l : Fin 3) :
    (iiGaugeWitnessWord [l])ᴴ = iiGaugeWitnessWord [l] := by
  let W := iiGaugeWitnessWord [l]
  have hu : Wᴴ * W = 1 := ii_gate_unitary l
  have hs : W * W = 1 := by
    let r := iiScale iiSqrtTwo
    let s := iiScale iiSqrtTwo⁻¹
    let L := iiCast (iiGateRat l)
    have hCancel : s * r = 1 := ii_scale_inverse.1
    have hL : L * L = 1 := by
      dsimp only [L]
      rw [show iiCast (iiGateRat l) * iiCast (iiGateRat l) =
          iiCast (iiGateRat l * iiGateRat l) from Matrix.map_mul.symm,
        Matrix.ext (ii_gate_involutions l)]
      simp [iiCast]
    have hW : W = r * L * s := by
      simp [W, iiGaugeWitnessWord, iiWordRat, r,s,L]
    rw [hW]
    calc
      _ = r * L * (s * r) * L * s := by simp only [Matrix.mul_assoc]
      _ = r * s := by rw [hCancel, Matrix.mul_one, Matrix.mul_assoc r, hL, Matrix.mul_one]
      _ = 1 := ii_scale_inverse.2
  change Wᴴ = W
  calc
    Wᴴ = Wᴴ * (W * W) := by rw [hs, Matrix.mul_one]
    _ = W := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem ii_word_trace (word : List (Fin 3)) (ρ : Density Qubit) :
    (nativeMatterReadout (iiGaugeWitnessWord word) iiGaugeWitnessSource ρ.matrix).trace = 1 := by
  have hRat : iiSourceRat.trace = 1 := by decide +kernel
  have hOne : iiGaugeWitnessSource.trace = 1 := by
    calc
      _ = (Rat.castHom ℂ) iiSourceRat.trace := by
        simp only [iiGaugeWitnessSource, iiCast, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
      _ = 1 := by rw [hRat,map_one]
  let W := iiGaugeWitnessWord word
  let X := iiGaugeWitnessSource ⊗ₖ ρ.matrix
  calc
    _ = (W * X * Wᴴ).trace := by
      simp only [nativeMatterReadout, Matrix.trace, Matrix.diag_apply, partialTraceRight, Fintype.sum_prod_type, X, W]
    _ = (Wᴴ * W * X).trace := Matrix.trace_mul_cycle _ _ _
    _ = 1 := by
      rw [show Wᴴ * W = 1 from ii_word_unitary word, Matrix.one_mul]
      simp only [X,Matrix.trace_kronecker,hOne,ρ.trace_one,one_mul]

/-- The physical output of every word in the balanced II witness
has an exact convex product decomposition for every mediator density. -/
theorem ii_gauge_witness_word_sep (word : List (Fin 3)) (ρ : Density Qubit) :
    Classification.SeparableMatrix
      (nativeMatterReadout (iiGaugeWitnessWord word) iiGaugeWitnessSource ρ.matrix) := by
  apply (PPT2x2.native_ppt_iff_separable _ _ (ii_word_trace word ρ)).mp
  · exact ii_gauge_witness_word_ppt word ρ.matrix ρ.positive
  · exact partialTraceRight_positive _
      ((ii_witness_source_positive.kronecker ρ.positive).mul_mul_conjTranspose_same _)

/-- The checked PPT witness return excludes the literal positive GIE
threshold whenever the model reads this witness output. -/
theorem ii_gauge_witness_word_not_gie (m : ConcreteSemantics.Model)
    (word : List (Fin 3)) (ρ : Density Qubit)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      nativeMatterReadout (iiGaugeWitnessWord word) iiGaugeWitnessSource ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact ii_gauge_witness_word_ppt word ρ.matrix ρ.positive

end IIWitness

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedCloseAll
