import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish

/-! Mediator-only signed transports in the strict cross-order IG/GI setting. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFinish

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeR2CloseAll HeadlineShadowGQuantumB2NativeR2IGGIClose

open private localLiftA_mediator_tensor localLiftB_mediator_tensor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
open private scalar_monomial_perm factored_support swap_word from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClose
open private tensor_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish
open private matterBlock matterBlock_mul matterBlock_kronecker from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_single_conjugation matterBlock_adjoint from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private physicalSign physicalSign_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem mediatorOnly_unitary (ctx : QuantumContext B) (V : BusMat B)
    (hV : (1 : Matter) ⊗ₖ V ∈ ctx.G) : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
  have hu := ctx.hG_unit _ hV
  constructor
  · apply tensor_injective
    simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_kronecker_one] using hu.1
  · apply tensor_injective
    simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_kronecker_one] using hu.2

private theorem mediatorOnly_kernel_forward (ctx : QuantumContext B) (V : BusMat B)
    (hV : (1 : Matter) ⊗ₖ V ∈ ctx.G) (X : BusMat B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (V * X * Vᴴ) := by
  let W := (1 : Matter) ⊗ₖ V
  have hInput : W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ = ctx.ω.matrix ⊗ₖ (V * X * Vᴴ) := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hPop := (ctx.hAnn W hV X hX).2
  have hDiag (j : Label B) : (V * X * Vᴴ) j j = 0 := by
    have hv := hPop j
    rw [compressedEffect_trace_eq_diag_sum, hInput] at hv
    simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul] at hv
    change ctx.ω.matrix.trace * (V * X * Vᴴ) j j = 0 at hv
    simpa only [ctx.ω.trace_one, one_mul] using hv
  refine ⟨?_,?_⟩
  · intro j
    have hv := (ctx.hAnn (ctx.T * W) (ctx.hG_mul _ ctx.hT_mem _ hV) X hX).2 j
    rw [compressedEffect_trace_eq_diag_sum] at hv ⊢
    have hEq : (ctx.T * W) * (ctx.ω.matrix ⊗ₖ X) * (ctx.T * W)ᴴ =
        ctx.T * (ctx.ω.matrix ⊗ₖ (V * X * Vᴴ)) * ctx.Tᴴ := by
      rw [← hInput, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [hEq] at hv
  · intro c
    rw [trace_orderProj_mul]
    simp [hDiag]

/-- A mediator-only signed transport is an automorphism of the exact terminal
kernel. Admission of both the transport and the terminal after that transport
supplies the two population conditions used in the proof. -/
theorem mediatorOnly_kernel_iff (ctx : QuantumContext B) (V : BusMat B)
    (hV : (1 : Matter) ⊗ₖ V ∈ ctx.G) (X : BusMat B) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (V * X * Vᴴ) ↔
      InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
  refine ⟨?_,mediatorOnly_kernel_forward ctx V hV X⟩
  intro hX
  have ha : (1 : Matter) ⊗ₖ Vᴴ ∈ ctx.G := by
    simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using
      ctx.hG_adj _ hV
  have hx := mediatorOnly_kernel_forward ctx Vᴴ ha _ hX
  have hu := (mediatorOnly_unitary ctx V hV).1
  have hUndo : Vᴴ * (V * X * Vᴴ) * Vᴴᴴ = X := by
    simp only [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  rwa [hUndo] at hx

/-- A routed mediator-only element preserves the entire phase line and its
edge support. The scalar weights on individual columns can have any phases. -/
theorem mediatorOnly_preserves_strict_phase (ctx : QuantumContext B) (H : BusMat B)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (V : BusMat B) (hV : (1 : Matter) ⊗ₖ V ∈ ctx.G)
    (p : Equiv.Perm (Label B)) (hp : ∀ r i, V r i ≠ 0 ↔ r = p i) :
    (∃ z : ℂ, z ≠ 0 ∧ Vᴴ * H * V = z • H) ∧
      ∀ i j, H (p i) (p j) = 0 ↔ H i j = 0 := by
  obtain ⟨d,z,hPhase⟩ := mem_L_complex_of_ann_kern H hd hn (Vᴴ * H * V) (by
    intro X hDiag hTr
    have hX := (mediatorOnly_kernel_iff ctx V hV X).2 ((hk X).2 ⟨hDiag,hTr⟩)
    have he := ((hk _).1 hX).2
    rw [Matrix.mul_assoc Vᴴ, Matrix.mul_assoc Vᴴ, Matrix.trace_mul_comm Vᴴ]
    simpa only [Matrix.mul_assoc] using he)
  have hZero (r i : Label B) (h : r ≠ p i) : V r i = 0 :=
    not_not.mp fun he => h ((hp r i).1 he)
  have hNonzero (i : Label B) : V (p i) i ≠ 0 := (hp _ _).2 rfl
  have hEntry (i j : Label B) : (Vᴴ * H * V) i j =
      star (V (p i) i) * H (p i) (p j) * V (p j) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (p j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (p i)]
      · rw [Matrix.conjTranspose_apply]
      · intro r _ hr
        simp [Matrix.conjTranspose_apply,hZero r i hr]
      · simp
    · intro r _ hr
      rw [hZero r j hr,mul_zero]
    · simp
  have hdZero : d = 0 := by
    funext i
    have he := congrFun (congrFun hPhase i) i
    simpa [hEntry,hd] using he.symm
  have hPhase' : Vᴴ * H * V = z • H := by
    simpa [hdZero] using hPhase
  have hz : z ≠ 0 := by
    intro hz
    have hv := (mediatorOnly_unitary ctx V hV).2
    have he := congrArg (fun M : BusMat B => V * M * Vᴴ) hPhase'
    change V * (Vᴴ * H * V) * Vᴴ = V * (z • H) * Vᴴ at he
    rw [hz,zero_smul,Matrix.mul_zero,Matrix.zero_mul] at he
    have hUndo : V * (Vᴴ * H * V) * Vᴴ = H := by
      simp only [← Matrix.mul_assoc, hv, Matrix.one_mul]
      rw [Matrix.mul_assoc, hv, Matrix.mul_one]
    exact hn (hUndo.symm.trans he)
  refine ⟨⟨z,hz,hPhase'⟩, fun i j => ?_⟩
  have he := congrFun (congrFun hPhase' i) j
  simp only [hEntry,Matrix.smul_apply,smul_eq_mul] at he
  constructor
  · intro hh
    rw [hh,mul_zero,zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hz
  · intro hh
    rw [hh,mul_zero] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hNonzero j))).resolve_left
      (star_ne_zero.mpr (hNonzero i))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem mediatorOnly_support (l : LocalLetter B) (V : BusMat B)
    (h : l.toMatrix = (1 : Matter) ⊗ₖ V) (r i : Label B) :
    letterSupport l r i ↔ V r i ≠ 0 := by
  change (∃ a b : Path, l.toMatrix (a,r) (b,i) ≠ 0) ↔ _
  rw [h]
  constructor
  · rintro ⟨a,b,hab⟩ hz
    exact hab (by simp [Matrix.kroneckerMap_apply,hz])
  · intro hv
    exact ⟨(0,0),(0,0),by simpa [Matrix.kroneckerMap_apply] using hv⟩

/-- Every admitted mediator-only update is a routed scalar matrix. This applies
to signed products regardless of the sites used to realize the product. -/
theorem ctx_IG_cross_mediatorOnly_routes
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (V : BusMat B) (hV : (1 : Matter) ⊗ₖ V ∈ ctx.G) :
    ∃ p : Equiv.Perm (Label B), ∀ r i, V r i ≠ 0 ↔ r = p i := by
  let l : LocalLetter B := .siteB ((1 : QMat) ⊗ₖ V)
  have hLift : l.toMatrix = (1 : Matter) ⊗ₖ V := localLiftB_mediator_tensor V
  have hMem : localLiftB ((1 : QMat) ⊗ₖ V) ∈ ctx.G := by
    change l.toMatrix ∈ ctx.G
    rwa [hLift]
  obtain ⟨S,U,hS,hU,hEq,hMono⟩ :=
    ctx_IG_full_siteB_monomial ctx H hH hd hk hFull hr x y hx hy he _ hMem
  obtain ⟨p,hp⟩ := scalar_monomial_perm S hS.1 hMono
  refine ⟨p,fun r i => (mediatorOnly_support l V hLift r i).symm.trans ?_⟩
  change letterSupport (.siteB ((1 : QMat) ⊗ₖ V)) r i ↔ _
  rw [hEq]
  exact (factored_support S U (fun j => (hU j).1) r i).trans (hp r i)

open private inQuantumShadowKernel_swap_iff swapWholeMatrix_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

/-- The same routing conclusion in the exchanged matter frame. -/
theorem ctx_GI_cross_mediatorOnly_routes
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (V : BusMat B) (hV : (1 : Matter) ⊗ₖ V ∈ ctx.G) :
    ∃ p : Equiv.Perm (Label B), ∀ r i, V r i ≠ 0 ↔ r = p i := by
  apply ctx_IG_cross_mediatorOnly_routes ctx.swap H hH hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hFull hr x y hx hy he V
  change swapWholeMatrix ((1 : Matter) ⊗ₖ V) ∈ ctx.G
  have heq : swapWholeMatrix ((1 : Matter) ⊗ₖ V) = (1 : Matter) ⊗ₖ V := by
    calc
      _ = swapWholeMatrix (localLiftA ((1 : QMat) ⊗ₖ V)) :=
        congrArg swapWholeMatrix (localLiftA_mediator_tensor V).symm
      _ = localLiftB ((1 : QMat) ⊗ₖ V) := swapWholeMatrix_localLiftA _
      _ = _ := localLiftB_mediator_tensor V
  exact heq.symm ▸ hV

/-- One and the same thin-site letter exhibits a genuine split and has a
nontrivial matter action. In particular a thin alphabet of mediator-only
letters cannot realize strict cross-order geometry. -/
theorem ctx_IG_cross_split_is_matter_coupled
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hG : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∃ i j k g, i ≠ j ∧ LocalLetter.siteA g ∈ word ∧
      ((letterSupport (.siteA g) i k ∧ letterSupport (.siteA g) j k) ∨
        (letterSupport (.siteA g) k i ∧ letterSupport (.siteA g) k j)) ∧
      ∀ V : BusMat B, localLiftA g ≠ (1 : Matter) ⊗ₖ V := by
  obtain ⟨i,j,hij,g,hg,k,hSplit⟩ :=
    ctx_IG_cross_has_genuineSplit ctx H hH hd hk hFull hr x y hx hy he word hT hG
  refine ⟨i,j,k,g,hij,hg,hSplit,?_⟩
  intro V hV
  have hMem := hG _ hg
  change localLiftA g ∈ ctx.G at hMem
  rw [hV] at hMem
  obtain ⟨p,hp⟩ := ctx_IG_cross_mediatorOnly_routes ctx H hH hd hk hFull hr x y hx hy he V hMem
  have hRoute r s := (mediatorOnly_support (.siteA g) V hV r s).trans (hp r s)
  rcases hSplit with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact hij (((hRoute i k).mp h₁).trans ((hRoute j k).mp h₂).symm)
  · exact hij (p.injective (((hRoute k i).mp h₁).symm.trans ((hRoute k j).mp h₂)))

/-- The GI witness, expressed in the exchanged matter frame. -/
theorem ctx_GI_cross_split_is_matter_coupled
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hG : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∃ i j k g, i ≠ j ∧ LocalLetter.siteA g ∈ word.map LocalLetter.swap ∧
      ((letterSupport (.siteA g) i k ∧ letterSupport (.siteA g) j k) ∨
        (letterSupport (.siteA g) k i ∧ letterSupport (.siteA g) k j)) ∧
      ∀ V : BusMat B, localLiftA g ≠ (1 : Matter) ⊗ₖ V := by
  obtain ⟨hT',hG'⟩ := swap_word ctx word hT hG
  exact ctx_IG_cross_split_is_matter_coupled ctx.swap H hH hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X))
    hFull hr x y hx hy he _ hT' hG'

/-- A pair of invertible output blocks in one terminal column can only
arrive in the same physical order. If their reverse population pairing is
nonzero, that pair is a phase edge. The weighted comparison suffices for
this inference even if the preparation is singular. -/
theorem ctx_terminal_invertible_column_overlap_same_order_phase_edge
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i r s : Label B) (hrs : r ≠ s)
    (hr : IsUnit (matterBlock ctx.T r i)) (hs : IsUnit (matterBlock ctx.T s i))
    (hOverlap : ((matterBlock ctx.T r i)ᴴ * ctx.ω.matrix * matterBlock ctx.T s i).trace ≠ 0) :
    r.1 = s.1 ∧ H s r ≠ 0 := by
  let Z : CMatrix (Whole (Label B)) (Whole (Label B)) := outputOrderSign Prod.fst
  have hEq : (Z * ctx.T) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
    rw [← hCompare]
    change _ = ctx.T * ((ctx.Tᴴ * Z * ctx.T) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    simp only [← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
  have hBlock (A : CMatrix (Whole (Label B)) (Whole (Label B))) (M : Matter)
      (d : Label B → ℂ) (k : Label B) :
      matterBlock (A * (M ⊗ₖ Matrix.diagonal d)) k i =
        d i • (matterBlock A k i * M) := by
    rw [matterBlock_mul, Finset.sum_eq_single i]
    · simp only [matterBlock_kronecker, Matrix.diagonal_apply_eq, Matrix.mul_smul]
    · intro j _ hj
      simp [matterBlock_kronecker,Matrix.diagonal_apply_ne _ hj]
    · simp
  have hSign (k : Label B) (hu : IsUnit (matterBlock ctx.T k i)) :
      physicalSign k.1 = f i * (K * ctx.ω.matrix).trace := by
    have hRow : matterBlock (Z * ctx.T) k i = physicalSign k.1 • matterBlock ctx.T k i := by
      ext p q
      change (Z * ctx.T) (p,k) (q,i) = _
      simp only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      rfl
    have h := congrArg (fun W => matterBlock W k i) hEq
    change matterBlock ((Z * ctx.T) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) k i =
      matterBlock (ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)) k i at h
    rw [← Matrix.diagonal_one, hBlock, hBlock, hRow, one_smul,
      Matrix.smul_mul] at h
    have hc : matterBlock ctx.T k i * (physicalSign k.1 • ctx.ω.matrix) =
        matterBlock ctx.T k i * (f i • (K * ctx.ω.matrix)) := by
      simpa only [Matrix.mul_smul] using h
    have ht := congrArg Matrix.trace (hu.mul_left_cancel hc)
    simpa only [Matrix.trace_smul, smul_eq_mul, ctx.ω.trace_one, mul_one] using ht
  refine ⟨physicalSign_injective ((hSign r hr).trans (hSign s hs).symm), ?_⟩
  intro hForbidden
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit r s) := by
    apply (hk _).2
    refine ⟨fun j => ?_, (trace_mul_matUnit H r s).trans hForbidden⟩
    have hn : ¬ (j = r ∧ j = s) := fun h => hrs (h.1.symm.trans h.2)
    simp [matUnit,hn]
  have hPop := (ctx.hAnn _ (ctx.hG_adj _ ctx.hT_mem) _ hX).2 i
  have hSingle : matUnit r s = Matrix.single r s (1 : ℂ) := by
    ext u v
    simp [matUnit, Matrix.single_apply, eq_comm]
  rw [compressedEffect_trace_eq_diag_sum, hSingle] at hPop
  change (matterBlock (ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single r s 1) * ctx.Tᴴᴴ) i i).trace = 0
    at hPop
  rw [matterBlock_single_conjugation, matterBlock_adjoint, matterBlock_adjoint,
    Matrix.conjTranspose_conjTranspose] at hPop
  exact hOverlap hPop

/-- A cross-only phase cannot be incident to a terminal input column whose
blocks are all proportional to a single unitary. Other columns and all
off-column spectator controls may be arbitrary. -/
theorem ctx_cross_only_phase_zero_of_common_unitary_column
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Label B) (hij : i ≠ j) (U : Matter) (hu : Uᴴ * U = 1)
    (c : Label B → ℂ) (hCol : ∀ r, matterBlock ctx.T r i = c r • U) : H i j = 0 := by
  have hu' := mul_eq_one_comm.mp hu
  have hUnit (k : Label B) (h : c k ≠ 0) : IsUnit (matterBlock ctx.T k i) := by
    rw [hCol]
    apply IsUnit.of_mul_eq_one ((c k)⁻¹ • Uᴴ)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h, hu', one_smul]
  have hUnique (r s : Label B) (hr : c r ≠ 0) (hs : c s ≠ 0) : r = s := by
    by_contra hrs
    have ht : ((matterBlock ctx.T r i)ᴴ * ctx.ω.matrix * matterBlock ctx.T s i).trace ≠ 0 := by
      rw [hCol, hCol, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.trace_smul, Matrix.trace_mul_cycle,
        hu', Matrix.one_mul, ctx.ω.trace_one, smul_eq_mul, mul_one]
      exact mul_ne_zero (star_ne_zero.mpr hr) hs
    obtain ⟨ho,he⟩ := ctx_terminal_invertible_column_overlap_same_order_phase_edge
      ctx H hk K f hCompare i r s hrs (hUnit r hr) (hUnit s hs) ht
    exact he (hCross s r ho.symm)
  have hGram (l : Label B) :
      (∑ k, (matterBlock ctx.T k i)ᴴ * matterBlock ctx.T k l) =
        if i = l then (1 : Matter) else 0 := by
    have h := congrArg (fun W => matterBlock W i l) (ctx.hG_unit _ ctx.hT_mem).1
    change matterBlock (ctx.Tᴴ * ctx.T) i l = matterBlock 1 i l at h
    rw [matterBlock_mul] at h
    simp_rw [matterBlock_adjoint] at h
    rw [h]
    ext a b
    by_cases hil : i = l <;> simp [matterBlock, Matrix.one_apply, hil]
  obtain ⟨k,hk0⟩ : ∃ k, c k ≠ 0 := by
    by_contra! hz
    have h := hGram i
    simp [hCol, hz] at h
  have hZero (l : Label B) (h : l ≠ k) : matterBlock ctx.T l i = 0 := by
    have he : c l = 0 := not_not.mp fun hn => h (hUnique _ _ hn hk0)
    rw [hCol, he, zero_smul]
  have hOrth : matterBlock ctx.T k j = 0 := by
    have h := hGram j
    rw [if_neg hij, Finset.sum_eq_single k] at h
    · rw [hCol, Matrix.conjTranspose_smul, Matrix.smul_mul] at h
      have he := (smul_eq_zero.mp h).resolve_left (star_ne_zero.mpr hk0)
      exact (IsUnit.of_mul_eq_one U hu).mul_left_cancel (he.trans (Matrix.mul_zero _).symm)
    · intro l _ hl
      rw [hZero l hl, Matrix.conjTranspose_zero, Matrix.zero_mul]
    · simp
  have hPop (r : Label B) : (compressedEffect ctx.ω.matrix ctx.T r * matUnit j i).trace = 0 := by
    have hSingle : matUnit j i = Matrix.single j i (1 : ℂ) := by
      ext a b
      simp [matUnit, Matrix.single_apply, eq_comm]
    rw [hSingle, compressedEffect_trace_eq_diag_sum]
    change (matterBlock (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single j i 1) * ctx.Tᴴ) r r).trace = 0
    rw [matterBlock_single_conjugation]
    by_cases hr : r = k
    · subst r
      rw [hOrth, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
    · rw [hZero r hr, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.trace_zero]
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
    refine ⟨hPop,fun a => ?_⟩
    rw [trace_orderProj_mul]
    exact Finset.sum_eq_zero fun b _ => by
      have hn : ¬ ((a,b) = j ∧ (a,b) = i) := fun h => hij (h.2.symm.trans h.1)
      simp [matUnit,hn]
  simpa only [trace_mul_matUnit] using ((hk _).1 hX).2

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFinish
