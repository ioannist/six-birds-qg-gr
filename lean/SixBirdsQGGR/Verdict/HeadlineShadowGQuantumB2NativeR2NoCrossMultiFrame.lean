import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossDualAnn

/-! Signed order-image comparisons with independent input and output matter frames. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMultiFrame

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR2NoCrossFinish
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedMaster HeadlineShadowGQuantumB2NativeR2NoCrossDualAnn

open private conditionalGate conditionalGate_one conditionalGate_mul conditionalGate_adjoint
  conditionalGate_injective conditionalGate_constant conditionalGate_readout_single liftedFrame
  liftedFrame_unitary commonOrder from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossDualAnn
open private site_powers_admitted from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish
open private forbidden_single_kernel from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
open private profile_full_cross from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossComplete

private abbrev Label (B : Type) := Qubit × B
private abbrev Bus (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B]

/-- A controlled mediator action between independently specified matter frames. -/
def twoFrameGate (F E : Matter) (V : Path → Bus B) : Gate B :=
  liftedFrame E * conditionalGate V * (liftedFrame F)ᴴ

private theorem unitary_conj_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F X : CMatrix ι ι) (hF : Fᴴ * F = 1) (hX : F * X * Fᴴ = 0) : X = 0 := by
  calc
    X = (Fᴴ * F) * X * (Fᴴ * F) := by rw [hF, Matrix.one_mul, Matrix.mul_one]
    _ = Fᴴ * (F * X * Fᴴ) * F := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

private theorem twoFrameGate_readout (F E : Matter) (V : Path → Bus B) (ω : Matter)
    (X : Bus B) :
    nativeMatterReadout (twoFrameGate F E V) ω X =
      E * nativeMatterReadout (conditionalGate V) (Fᴴ * ω * F) X * Eᴴ := by
  have hInput : (liftedFrame (B := B) F)ᴴ * (ω ⊗ₖ X) * liftedFrame F =
      (Fᴴ * ω * F) ⊗ₖ X := by
    simp only [liftedFrame, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  change partialTraceRight (twoFrameGate F E V * (ω ⊗ₖ X) * (twoFrameGate F E V)ᴴ) = _
  calc
    _ = partialTraceRight (liftedFrame E *
        (conditionalGate V * ((liftedFrame F)ᴴ * (ω ⊗ₖ X) * liftedFrame F) *
          (conditionalGate V)ᴴ) * (liftedFrame E)ᴴ) := by
      simp only [twoFrameGate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    _ = _ := by
      rw [hInput]
      simp only [liftedFrame, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        partialTraceRight_conj_left]
      rfl

private theorem twoFrameGate_adjoint (F E : Matter) (V : Path → Bus B) :
    (twoFrameGate F E V)ᴴ = twoFrameGate E F (fun p => (V p)ᴴ) := by
  simp only [twoFrameGate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conditionalGate_adjoint, Matrix.mul_assoc]

private theorem twoFrameGate_mul (F E L : Matter) (hE : Eᴴ * E = 1)
    (U V : Path → Bus B) :
    twoFrameGate E L U * twoFrameGate F E V = twoFrameGate F L (fun p => U p * V p) := by
  change (liftedFrame L * conditionalGate U * (liftedFrame E)ᴴ) *
    (liftedFrame E * conditionalGate V * (liftedFrame F)ᴴ) = _
  rw [← Matrix.mul_assoc _ (liftedFrame E * conditionalGate V) _,
    ← Matrix.mul_assoc _ (liftedFrame E) (conditionalGate V),
    Matrix.mul_assoc (liftedFrame L * conditionalGate U) _ _,
    liftedFrame_unitary E hE, Matrix.mul_one, Matrix.mul_assoc _ (conditionalGate U) _,
    conditionalGate_mul]
  rfl

private theorem twoFrameGate_one (F : Matter) (hF : Fᴴ * F = 1) :
    twoFrameGate (B := B) F F (fun _ => 1) = 1 := by
  rw [twoFrameGate, conditionalGate_one, Matrix.mul_one,
    mul_eq_one_comm.mp (liftedFrame_unitary (B := B) F hF)]

private theorem twoFrameGate_constant (F : Matter) (hF : Fᴴ * F = 1) (Q : Bus B) :
    twoFrameGate F F (fun _ => Q) = (1 : Matter) ⊗ₖ Q := by
  simp only [twoFrameGate, conditionalGate_constant, liftedFrame, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    mul_eq_one_comm.mp hF]

private theorem twoFrameGate_injective (F E : Matter) (hF : Fᴴ * F = 1) (hE : Eᴴ * E = 1) :
    Function.Injective (twoFrameGate F E : (Path → Bus B) → Gate B) := by
  intro U V h
  apply conditionalGate_injective
  have unframe (S : Path → Bus B) :
      (liftedFrame E)ᴴ * twoFrameGate F E S * liftedFrame F = conditionalGate S := by
    change (liftedFrame E)ᴴ * (liftedFrame E * conditionalGate S * (liftedFrame F)ᴴ) *
      liftedFrame F = _
    rw [← Matrix.mul_assoc _ _ (liftedFrame F)ᴴ, ← Matrix.mul_assoc _ _ (conditionalGate S),
      liftedFrame_unitary E hE, Matrix.one_mul, Matrix.mul_assoc, liftedFrame_unitary F hF,
      Matrix.mul_one]
  rw [← unframe U, ← unframe V, h]

variable [Nonempty B]

/-- A visible pair compares the conditional mediator order images using
the input frame. The actual admitted gate can have any unitary output frame. -/
theorem ctx_two_frame_order_images_eq (ctx : QuantumContext B) (H : Bus B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (F E : Matter) (hF : Fᴴ * F = 1) (hE : Eᴴ * E = 1)
    (V : Path → Bus B) (hV : twoFrameGate F E V ∈ ctx.G)
    (p q : Path) (hSeen : FramePairVisible ctx F p q) :
    V p * orderProj 0 * (V p)ᴴ = V q * orderProj 0 * (V q)ᴴ := by
  let C := (V q)ᴴ * V p
  have hU (r : Path) : V r * (V r)ᴴ = 1 := by
    have he := (ctx.hG_unit _ hV).2
    rw [twoFrameGate_adjoint, twoFrameGate_mul E F E hF] at he
    exact congrFun (twoFrameGate_injective (B := B) E E hE hE
        (he.trans (twoFrameGate_one E hE).symm)) r
  obtain ⟨n,hSeen⟩ := hSeen
  have hTriangular : C.BlockTriangular Prod.fst := by
    intro i j hij
    have hi : i.1 = 1 := by
      generalize h : i.1 = a at hij ⊢
      fin_cases a <;> simp_all
    have hj : j.1 = 0 := by
      generalize h : j.1 = a at hij ⊢
      fin_cases a <;> simp_all
    let X : Bus B := Matrix.single j i 1
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
      forbidden_single_kernel ctx H hk j i (fun h => (ne_of_lt hij) (congrArg Prod.fst h))
        (hCross i j (ne_of_gt hij))
    have hSupp (r s : Label B) (h : X r s ≠ 0) : r.1 = 0 ∧ s.1 = 1 := by
      by_contra ht
      exact h (Matrix.single_apply_of_ne _ _ _ _ _ (fun e => ht
        ⟨(congrArg Prod.fst e.1.symm).trans hj, (congrArg Prod.fst e.2.symm).trans hi⟩))
    have he := ctx_clock_right_supported_annihilation ctx _ hV X hX 0 1 hSupp n
    rw [twoFrameGate_readout] at he
    have hz := congrFun (congrFun (unitary_conj_zero E _ hE he) p) q
    change nativeMatterReadout (conditionalGate V) (Fᴴ * clockedMatter ctx 0 1 n * F)
      (Matrix.single j i 1) p q = 0 at hz
    rw [conditionalGate_readout_single] at hz
    exact (mul_eq_zero.mp hz).resolve_left hSeen
  have hC : Cᴴ * C = 1 := by
    change ((V q)ᴴ * V p)ᴴ * ((V q)ᴴ * V p) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc (V p)ᴴ, ← Matrix.mul_assoc (V q), hU q, Matrix.one_mul,
      mul_eq_one_comm.mp (hU p)]
  haveI := invertibleOfLeftInverse C Cᴴ hC
  have hTriAdjoint : Cᴴ.BlockTriangular Prod.fst := by
    rw [← Matrix.inv_eq_left_inv hC]
    exact Matrix.blockTriangular_inv_of_blockTriangular hTriangular
  have hOff (i j : Label B) (hij : i.1 ≠ j.1) : C i j = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · simpa only [Matrix.conjTranspose_apply, star_eq_zero] using
        hTriAdjoint (i := j) (j := i) h
    · exact hTriangular h
  have hComm : Commute C (orderProj (B := B) 0) := by
    show C * orderProj 0 = orderProj 0 * C
    ext i j
    rw [orderProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : i.1 = j.1
    · rw [h, mul_comm]
    · rw [hOff i j h, zero_mul, mul_zero]
  have hLC : V q * C = V p := by
    rw [show C = (V q)ᴴ * V p from rfl, ← Matrix.mul_assoc, hU q, Matrix.one_mul]
  have hRC : C * (V p)ᴴ = (V q)ᴴ := by
    rw [show C = (V q)ᴴ * V p from rfl, Matrix.mul_assoc, hU p, Matrix.mul_one]
  calc
    V p * orderProj 0 * (V p)ᴴ = V q * (C * orderProj 0) * (V p)ᴴ := by
      rw [← Matrix.mul_assoc, hLC]
    _ = V q * (orderProj 0 * C) * (V p)ᴴ := by rw [hComm.eq]
    _ = V q * orderProj 0 * (V q)ᴴ := by
      rw [Matrix.mul_assoc (V q) (orderProj 0 * C), Matrix.mul_assoc (orderProj 0) C,
        hRC, ← Matrix.mul_assoc]


private def rayMatrix (e : Path ≃ Path) : Matter :=
  fun p q => if p = e q then 1 else 0

private theorem rayMatrix_unitary (e : Path ≃ Path) :
    (rayMatrix e)ᴴ * rayMatrix e = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (e p)]
  · simp [rayMatrix, Matrix.conjTranspose_apply, Matrix.one_apply]
  · intro r _ hr
    simp [rayMatrix, Matrix.conjTranspose_apply, hr]
  · simp

private def rayGate (e : Path ≃ Path) (V : Path → Bus B) : Gate B :=
  fun p q => if p.1 = e q.1 then V q.1 p.2 q.2 else 0

omit [Nonempty B] in
private theorem rayGate_factor (e : Path ≃ Path) (V : Path → Bus B) :
    rayGate e V = liftedFrame (rayMatrix e) * conditionalGate V := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · by_cases he : p = e q <;>
      simp [rayGate, liftedFrame, rayMatrix, Matrix.kroneckerMap_apply, conditionalGate, he,
        Matrix.one_apply]
  · intro r _ hr
    simp [conditionalGate, hr]
  · simp

omit [DecidableEq B] [Nonempty B] in
private theorem rayGate_mul (e d : Path ≃ Path) (U V : Path → Bus B) :
    rayGate e U * rayGate d V =
      rayGate (d.trans e) (fun p => U (d p) * V p) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (d q)]
  · by_cases he : p = e (d q) <;> simp [rayGate, he, Matrix.mul_apply]
  · intro r _ hr
    simp [rayGate, hr]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem rayGate_adjoint (e : Path ≃ Path) (V : Path → Bus B) :
    (rayGate e V)ᴴ = rayGate e.symm (fun p => (V (e.symm p))ᴴ) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases he : p = e.symm q
  · subst p
    simp [rayGate, Matrix.conjTranspose_apply]
  · have hn : q ≠ e p := fun h => he (by rw [h, e.symm_apply_apply])
    simp [rayGate, Matrix.conjTranspose_apply, he, hn]

/-- A controlled action can permute the matter rays independently of the mediator. -/
def framedRayGate (F : Matter) (e : Path ≃ Path) (V : Path → Bus B) : Gate B :=
  liftedFrame F * rayGate e V * (liftedFrame F)ᴴ

omit [Nonempty B] in
private theorem framedRayGate_twoFrame (F : Matter) (e : Path ≃ Path) (V : Path → Bus B) :
    framedRayGate F e V = twoFrameGate F (F * rayMatrix e) V := by
  rw [framedRayGate, rayGate_factor, ← Matrix.mul_assoc, twoFrameGate]
  change (F ⊗ₖ (1 : Bus B)) * (rayMatrix e ⊗ₖ (1 : Bus B)) * conditionalGate V *
    (liftedFrame F)ᴴ = ((F * rayMatrix e) ⊗ₖ (1 : Bus B)) * conditionalGate V *
    (liftedFrame F)ᴴ
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Nonempty B] in
private theorem framedRayGate_mul (F : Matter) (hF : Fᴴ * F = 1)
    (e d : Path ≃ Path) (U V : Path → Bus B) :
    framedRayGate F e U * framedRayGate F d V =
      framedRayGate F (d.trans e) (fun p => U (d p) * V p) := by
  change (liftedFrame F * rayGate e U * (liftedFrame F)ᴴ) *
    (liftedFrame F * rayGate d V * (liftedFrame F)ᴴ) = _
  rw [← Matrix.mul_assoc _ (liftedFrame F * rayGate d V) _,
    ← Matrix.mul_assoc _ (liftedFrame F) (rayGate d V),
    Matrix.mul_assoc (liftedFrame F * rayGate e U) _ _,
    liftedFrame_unitary F hF, Matrix.mul_one, Matrix.mul_assoc _ (rayGate e U) _,
    rayGate_mul]
  rfl

omit [Nonempty B] in
private theorem framedRayGate_adjoint (F : Matter) (e : Path ≃ Path) (V : Path → Bus B) :
    (framedRayGate F e V)ᴴ = framedRayGate F e.symm (fun p => (V (e.symm p))ᴴ) := by
  simp only [framedRayGate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    rayGate_adjoint, Matrix.mul_assoc]

omit [Nonempty B] in
private theorem framedRayGate_one (F : Matter) (hF : Fᴴ * F = 1) :
    framedRayGate (B := B) F (Equiv.refl Path) (fun _ => 1) = 1 :=
  twoFrameGate_one F hF

private theorem frame_mul_ray_unitary (F : Matter) (hF : Fᴴ * F = 1) (e : Path ≃ Path) :
    (F * rayMatrix e)ᴴ * (F * rayMatrix e) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF,
    Matrix.one_mul, rayMatrix_unitary]

/-- The two sites' output bits depend independently on their respective input bits. -/
def SitewiseRayPermutation (e : Path ≃ Path) : Prop :=
  ∃ (a b : Equiv.Perm Qubit), e = a.prodCongr b

private theorem sitewise_trans {e d : Path ≃ Path}
    (he : SitewiseRayPermutation e) (hd : SitewiseRayPermutation d) :
    SitewiseRayPermutation (e.trans d) := by
  obtain ⟨a,b,rfl⟩ := he
  obtain ⟨c,f,rfl⟩ := hd
  exact ⟨a.trans c, b.trans f, rfl⟩

private theorem sitewise_symm {e : Path ≃ Path} (he : SitewiseRayPermutation e) :
    SitewiseRayPermutation e.symm := by
  obtain ⟨a,b,rfl⟩ := he
  exact ⟨a.symm, b.symm, rfl⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem sitewise_active (l : LocalLetter B) {e : Path ≃ Path}
    (he : SitewiseRayPermutation e) :
    ∃ c : Equiv.Perm Qubit, ∀ p : Path, activeBit l (e p) = c (activeBit l p) := by
  obtain ⟨a,b,rfl⟩ := he
  cases l
  · exact ⟨a, fun _ => rfl⟩
  · exact ⟨b, fun _ => rfl⟩

/-- The dual comparison applies to a permuting continuation in its
original input frame. Only its actual matrix needs to be admitted. -/
theorem ctx_ray_order_images_eq (ctx : QuantumContext B) (H : Bus B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (F : Matter) (hF : Fᴴ * F = 1) (e : Path ≃ Path) (V : Path → Bus B)
    (hV : framedRayGate F e V ∈ ctx.G)
    (p q : Path) (hSeen : FramePairVisible ctx F p q) :
    V p * orderProj 0 * (V p)ᴴ = V q * orderProj 0 * (V q)ᴴ := by
  rw [framedRayGate_twoFrame] at hV
  exact ctx_two_frame_order_images_eq ctx H hk hCross _ _ hF (frame_mul_ray_unitary F hF e)
    V hV p q hSeen

omit [Nonempty B] in
private theorem commonOrder_of_two_branches (V : Path → Bus B)
    (hV : commonOrder V) (b : Path → Qubit) (U : Qubit → Bus B)
    (p q : Path) (hpq : b p ≠ b q)
    (hEq : (U (b p) * V p) * orderProj 0 * (U (b p) * V p)ᴴ =
      (U (b q) * V q) * orderProj 0 * (U (b q) * V q)ᴴ) :
    commonOrder (fun r => U (b r) * V r) := by
  obtain ⟨Q,hQ⟩ := hV
  have hImage (r : Path) : (U (b r) * V r) * orderProj 0 * (U (b r) * V r)ᴴ =
      U (b r) * Q * (U (b r))ᴴ := by
    calc
      _ = U (b r) * (V r * orderProj 0 * (V r)ᴴ) * (U (b r))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hQ r]
  rw [hImage, hImage] at hEq
  refine ⟨U (b p) * Q * (U (b p))ᴴ, fun r => ?_⟩
  change (U (b r) * V r) * orderProj 0 * (U (b r) * V r)ᴴ = _
  rw [hImage]
  have hr : b r = b p ∨ b r = b q := by
    generalize hb : b r = v
    generalize hp : b p = x at hpq ⊢
    generalize hq : b q = y at hpq ⊢
    fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all
  rcases hr with h | h
  · rw [h]
  · rw [h, hEq]

omit [Nonempty B] in
private theorem framedRayGate_commonOrder (F : Matter) (hF : Fᴴ * F = 1)
    (e : Path ≃ Path) (V : Path → Bus B) (hV : commonOrder V) :
    ∃ Q : Bus B, framedRayGate F e V * ((1 : Matter) ⊗ₖ orderProj 0) *
      (framedRayGate F e V)ᴴ = (1 : Matter) ⊗ₖ Q := by
  obtain ⟨Q, hQ⟩ := hV
  let E := F * rayMatrix e
  have hE := frame_mul_ray_unitary F hF e
  refine ⟨Q, ?_⟩
  rw [framedRayGate_twoFrame, ← twoFrameGate_constant F hF (orderProj 0), twoFrameGate_adjoint,
    twoFrameGate_mul _ _ _ hF, twoFrameGate_mul _ _ _ hF]
  exact (congrArg (twoFrameGate E E) (funext hQ)).trans (twoFrameGate_constant E hE Q)

/-- Backward order transport for words whose letters may mix or exchange
the two matter rays, while permuting each site's rays independently of the mediator. -/
theorem ctx_ray_word_backward_order (ctx : QuantumContext B) (H : Bus B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (F : Matter) (hF : Fᴴ * F = 1)
    (hSeenA : ∃ p q : Path, p.1 ≠ q.1 ∧ FramePairVisible ctx F p q)
    (hSeenB : ∃ p q : Path, p.2 ≠ q.2 ∧ FramePairVisible ctx F p q)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLetters : ∀ l ∈ word, ∃ (e : Path ≃ Path) (U : Qubit → Bus B),
      SitewiseRayPermutation e ∧ l.toMatrix = framedRayGate F e (fun p => U (activeBit l p))) :
    ∀ n : ℕ, ∃ Q : Bus B, ctx.Tᴴ ^ n * ((1 : Matter) ⊗ₖ orderProj 0) *
      (ctx.Tᴴ ^ n)ᴴ = (1 : Matter) ⊗ₖ Q := by
  have hCircuitMem (ls : List (LocalLetter B)) (hls : ∀ l ∈ ls, l.toMatrix ∈ ctx.G) :
      localCircuit ls ∈ ctx.G := by
    induction ls with
    | nil => exact ctx.hG_one
    | cons l ls ih =>
      exact ctx.hG_mul _ (ih (fun t ht => hls t (List.mem_cons_of_mem l ht)))
        _ (hls l List.mem_cons_self)
  have extend (ls : List (LocalLetter B))
      (hls : ∀ l ∈ ls, l.toMatrix ∈ ctx.G)
      (hRay : ∀ l ∈ ls, ∃ (e : Path ≃ Path) (U : Qubit → Bus B),
        SitewiseRayPermutation e ∧ l.toMatrix = framedRayGate F e (fun p => U (activeBit l p)))
      (e : Path ≃ Path) (V : Path → Bus B) (he : SitewiseRayPermutation e)
      (hV : framedRayGate F e V ∈ ctx.G) (hOrder : commonOrder V) :
      ∃ (d : Path ≃ Path) (S : Path → Bus B), SitewiseRayPermutation d ∧
        framedRayGate F d S = (localCircuit ls)ᴴ * framedRayGate F e V ∧ commonOrder S := by
    induction ls with
    | nil => exact ⟨e, V, he, by simp [localCircuit], hOrder⟩
    | cons l ls ih =>
      have hTail (t : LocalLetter B) (ht : t ∈ ls) := hls t (List.mem_cons_of_mem l ht)
      obtain ⟨d,S,hd,hS,hCommon⟩ := ih hTail (fun t ht => hRay t (List.mem_cons_of_mem l ht))
      obtain ⟨f,U,hf,hU⟩ := hRay l List.mem_cons_self
      have hMem : framedRayGate F d S ∈ ctx.G := by
        rw [hS]
        exact ctx.hG_mul _ (ctx.hG_adj _ (hCircuitMem ls hTail)) _ hV
      have hSigned := ctx.hG_adj _ (hls l List.mem_cons_self)
      let r := d.trans f.symm
      let v (p : Path) := activeBit l (r p)
      let J (p : Path) := (U (v p))ᴴ * S p
      have hr : SitewiseRayPermutation r := sitewise_trans hd (sitewise_symm hf)
      have hJ : framedRayGate F r J = l.toMatrixᴴ * framedRayGate F d S := by
        rw [hU, framedRayGate_adjoint, framedRayGate_mul F hF]
        rfl
      obtain ⟨p,q,hpq,hSee⟩ :
          ∃ p q, activeBit l p ≠ activeBit l q ∧ FramePairVisible ctx F p q := by
        cases l
        · exact hSeenA
        · exact hSeenB
      obtain ⟨c,hc⟩ := sitewise_active l hr
      have hpq' : v p ≠ v q := fun h => hpq (c.injective ((hc p).symm.trans (h.trans (hc q))))
      have hJmem : framedRayGate F r J ∈ ctx.G := hJ ▸ ctx.hG_mul _ hSigned _ hMem
      have hEq := ctx_ray_order_images_eq ctx H hk hCross F hF r J hJmem p q hSee
      refine ⟨r,J,hr,?_,commonOrder_of_two_branches S hCommon v (fun k => (U k)ᴴ) p q hpq' hEq⟩
      rw [hJ, hS, localCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hPow (n : ℕ) : ∃ (e : Path ≃ Path) (V : Path → Bus B), SitewiseRayPermutation e ∧
      framedRayGate F e V = ctx.Tᴴ ^ n ∧ commonOrder V := by
    induction n with
    | zero =>
      exact ⟨Equiv.refl Path, fun _ => 1, ⟨1,1,rfl⟩,
        by rw [pow_zero, framedRayGate_one F hF], orderProj 0, by simp⟩
    | succ n ih =>
      obtain ⟨e,V,he,hV,hOrder⟩ := ih
      have hVg : framedRayGate F e V ∈ ctx.G := hV ▸ site_powers_admitted ctx _ ctx.hT_mem n
      obtain ⟨d,S,hd,hS,hCommon⟩ := extend word hG hLetters e V he hVg hOrder
      exact ⟨d,S,hd,by rw [hS, hT, hV, pow_succ'],hCommon⟩
  intro n
  obtain ⟨e,V,_,hV,hOrder⟩ := hPow n
  rw [← hV]
  exact framedRayGate_commonOrder F hF e V hOrder

/-- IG/GI exclusion for one-site letters with product ray permutations
in fixed site bases. The literal letters may have no diagonal control frame. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_sitewise_ray_permutations
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : Bus B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hProfile :
      (MixedClockProfile ctx.swap ∧ (∀ a b, matterClockSliceSubspace ctx a b = ⊤)) ∨
      (MixedClockProfile ctx ∧ (∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)))
    (P Q : QMat) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLetters : ∀ l ∈ word, ∃ (e : Path ≃ Path) (U : Qubit → Bus B),
      SitewiseRayPermutation e ∧ l.toMatrix = framedRayGate (P ⊗ₖ Q) e (fun p => U (activeBit l p))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨hFullB,hFullA⟩ := profile_full_cross ctx hProfile
  have h01 : (0 : Qubit) ≠ 1 := by decide
  have hF : (P ⊗ₖ Q : Matter)ᴴ * (P ⊗ₖ Q) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hP, hQ,
      Matrix.one_kronecker_one]
  exact (ctx_no_strict_b2_of_mediator_order_history ctx H hH hd hn hk hCross
    (ctx_ray_word_backward_order ctx H hk hCross _ hF
      (ctx_framePairVisible_A ctx (hFullA _ _ h01) P Q hP hQ)
      (ctx_framePairVisible_B ctx (hFullB _ _ h01) P Q hP hQ) word hT hG hLetters)).elim


/-- The actual adjoint circuit follows a sequence of matching matter frames.
Each step uses its literal site's input bit to control the mediator action. -/
inductive BackwardFrameChain : Matter → List (LocalLetter B) → Matter → Prop
  | nil (F : Matter) : BackwardFrameChain F [] F
  | cons {F E L : Matter} {ls : List (LocalLetter B)} {l : LocalLetter B}
      (tail : BackwardFrameChain F ls E) (unitary : Lᴴ * L = 1)
      (step : ∃ U : Qubit → Bus B,
        l.toMatrixᴴ = twoFrameGate E L (fun p => U (activeBit l p))) :
      BackwardFrameChain F (l :: ls) L

/-- A loop of matching input and output frames can repeat under adjoint
terminal powers. The intermediate matter frames may vary at each letter. -/
theorem ctx_frame_chain_backward_order (ctx : QuantumContext B) (H : Bus B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (F : Matter) (hF : Fᴴ * F = 1)
    (hSeenA : ∃ p q : Path, p.1 ≠ q.1 ∧ FramePairVisible ctx F p q)
    (hSeenB : ∃ p q : Path, p.2 ≠ q.2 ∧ FramePairVisible ctx F p q)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hChain : BackwardFrameChain F word F) :
    ∀ n : ℕ, ∃ Q : Bus B, ctx.Tᴴ ^ n * ((1 : Matter) ⊗ₖ orderProj 0) *
      (ctx.Tᴴ ^ n)ᴴ = (1 : Matter) ⊗ₖ Q := by
  have extend (word' : List (LocalLetter B)) (E : Matter)
      (hChain' : BackwardFrameChain F word' E)
      (hG' : ∀ l ∈ word', l.toMatrix ∈ ctx.G)
      (V : Path → Bus B) (hV : twoFrameGate F F V ∈ ctx.G)
      (hOrder : commonOrder V) :
      Eᴴ * E = 1 ∧ ∃ S : Path → Bus B,
        twoFrameGate F E S = (localCircuit word')ᴴ * twoFrameGate F F V ∧
        twoFrameGate F E S ∈ ctx.G ∧ commonOrder S := by
    induction hChain' with
    | nil => exact ⟨hF,V,by simp [localCircuit],hV,hOrder⟩
    | @cons E L ls l _ hL hStep ih =>
      obtain ⟨hE,S,hS,hSMem,hCommon⟩ := ih (fun t ht => hG' t (List.mem_cons_of_mem l ht))
      obtain ⟨U,hU⟩ := hStep
      let J (p : Path) := U (activeBit l p) * S p
      have hJ : twoFrameGate F L J = l.toMatrixᴴ * twoFrameGate F E S := by
        rw [hU, twoFrameGate_mul _ _ _ hE]
      have hJmem : twoFrameGate F L J ∈ ctx.G :=
        hJ ▸ ctx.hG_mul _ (ctx.hG_adj _ (hG' l List.mem_cons_self)) _ hSMem
      obtain ⟨p,q,hpq,hSee⟩ :
          ∃ p q, activeBit l p ≠ activeBit l q ∧ FramePairVisible ctx F p q := by
        cases l
        · exact hSeenA
        · exact hSeenB
      have hEq := ctx_two_frame_order_images_eq ctx H hk hCross _ _ hF hL J hJmem p q hSee
      refine ⟨hL,J,?_,hJmem,commonOrder_of_two_branches S hCommon (activeBit l) U p q hpq hEq⟩
      rw [hJ, hS, localCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hPow (n : ℕ) : ∃ V : Path → Bus B, twoFrameGate F F V = ctx.Tᴴ ^ n ∧ commonOrder V := by
    induction n with
    | zero => exact ⟨fun _ => 1, by rw [pow_zero, twoFrameGate_one F hF], orderProj 0, by simp⟩
    | succ n ih =>
      obtain ⟨V,hV,hOrder⟩ := ih
      have hVmem : twoFrameGate F F V ∈ ctx.G := hV ▸ site_powers_admitted ctx _ ctx.hT_mem n
      obtain ⟨_,S,hS,_,hCommon⟩ := extend word F hChain hG V hVmem hOrder
      exact ⟨S,by rw [hS, hT, hV, pow_succ'],hCommon⟩
  intro n
  obtain ⟨V,hV,Q,hQ⟩ := hPow n
  refine ⟨Q,?_⟩
  rw [← hV, ← twoFrameGate_constant F hF (orderProj 0), twoFrameGate_adjoint,
    twoFrameGate_mul _ _ _ hF, twoFrameGate_mul _ _ _ hF]
  exact (congrArg (twoFrameGate F F) (funext hQ)).trans (twoFrameGate_constant F hF Q)

/-- IG/GI exclusion for a literal word whose backward frames match at
each step and return to the initial product matter frame. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_frame_chain
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : Bus B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hProfile :
      (MixedClockProfile ctx.swap ∧ (∀ a b, matterClockSliceSubspace ctx a b = ⊤)) ∨
      (MixedClockProfile ctx ∧ (∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)))
    (P Q : QMat) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hChain : BackwardFrameChain (P ⊗ₖ Q) word (P ⊗ₖ Q)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨hFullB,hFullA⟩ := profile_full_cross ctx hProfile
  have h01 : (0 : Qubit) ≠ 1 := by decide
  have hF : (P ⊗ₖ Q : Matter)ᴴ * (P ⊗ₖ Q) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hP, hQ,
      Matrix.one_kronecker_one]
  exact (ctx_no_strict_b2_of_mediator_order_history ctx H hH hd hn hk hCross
    (ctx_frame_chain_backward_order ctx H hk hCross _ hF
      (ctx_framePairVisible_A ctx (hFullA _ _ h01) P Q hP hQ)
      (ctx_framePairVisible_B ctx (hFullB _ _ h01) P Q hP hQ) word hT hG hChain)).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMultiFrame
