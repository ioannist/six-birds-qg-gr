import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossComplete

/-! A signed cross-order matter test for a common matter frame.
A nonzero source entry compares two conditional mediator actions on every
admitted continuation. This gives a word induction when each letter's action
depends on one site bit in that frame. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossDualAnn

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR2NoCrossFinish
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedMaster

open private nativeMatterReadout_single clockSlicePairing_spectator siteBSlice_active from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private siteBSlice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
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

private def conditionalGate (V : Path → Bus B) : Gate B :=
  fun p q => if p.1 = q.1 then V p.1 p.2 q.2 else 0

omit [Fintype B] in
private theorem conditionalGate_one : conditionalGate (fun _ => (1 : Bus B)) = 1 := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q <;> by_cases hi : i = j <;> simp [conditionalGate, Matrix.one_apply, hp, hi]

omit [DecidableEq B] in
private theorem conditionalGate_mul (U V : Path → Bus B) :
    conditionalGate U * conditionalGate V = conditionalGate (fun p => U p * V p) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · by_cases hp : p = q
    · subst q; simp [conditionalGate, Matrix.mul_apply]
    · simp [conditionalGate, hp]
  · intro r _ hr
    simp [conditionalGate, Ne.symm hr]
  · simp

omit [Fintype B] [DecidableEq B] in
private theorem conditionalGate_adjoint (V : Path → Bus B) :
    (conditionalGate V)ᴴ = conditionalGate (fun p => (V p)ᴴ) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q
  · subst q; simp [conditionalGate, Matrix.conjTranspose_apply]
  · simp [conditionalGate, Matrix.conjTranspose_apply, hp, Ne.symm hp]

omit [Fintype B] [DecidableEq B] in
private theorem conditionalGate_injective : Function.Injective (conditionalGate :
    (Path → Bus B) → Gate B) := by
  intro U V h
  funext p i j
  simpa [conditionalGate] using congrFun (congrFun h (p,i)) (p,j)

omit [Fintype B] [DecidableEq B] in
private theorem conditionalGate_constant (Q : Bus B) :
    conditionalGate (fun _ => Q) = (1 : Matter) ⊗ₖ Q := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : p = q <;> simp [conditionalGate, Matrix.kroneckerMap_apply,h]

private abbrev liftedFrame (F : Matter) : Gate B := F ⊗ₖ (1 : Bus B)

private theorem liftedFrame_unitary (F : Matter) (hF : Fᴴ * F = 1) :
    (liftedFrame (B := B) F)ᴴ * liftedFrame F = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hF, Matrix.one_mul, Matrix.one_kronecker_one]

/-- A matter frame followed by a mediator action controlled by the matter basis. -/
def framedGate (F : Matter) (V : Path → Bus B) : Gate B :=
  liftedFrame F * conditionalGate V * (liftedFrame F)ᴴ

private theorem framedGate_one (F : Matter) (hF : Fᴴ * F = 1) :
    framedGate F (fun _ => (1 : Bus B)) = 1 := by
  rw [framedGate, conditionalGate_one, Matrix.mul_one,
    mul_eq_one_comm.mp (liftedFrame_unitary (B := B) F hF)]

private theorem framedGate_mul (F : Matter) (hF : Fᴴ * F = 1) (U V : Path → Bus B) :
    framedGate F U * framedGate F V = framedGate F (fun p => U p * V p) := by
  change (liftedFrame F * conditionalGate U * (liftedFrame F)ᴴ) *
    (liftedFrame F * conditionalGate V * (liftedFrame F)ᴴ) = _
  rw [← Matrix.mul_assoc _ (liftedFrame F * conditionalGate V) _,
    ← Matrix.mul_assoc _ (liftedFrame F) (conditionalGate V),
    Matrix.mul_assoc (liftedFrame F * conditionalGate U) _ _,
    liftedFrame_unitary F hF, Matrix.mul_one, Matrix.mul_assoc _ (conditionalGate U) _,
    conditionalGate_mul]
  rfl

private theorem framedGate_adjoint (F : Matter) (V : Path → Bus B) :
    (framedGate F V)ᴴ = framedGate F (fun p => (V p)ᴴ) := by
  simp only [framedGate, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conditionalGate_adjoint, Matrix.mul_assoc]

private theorem framedGate_injective (F : Matter) (hF : Fᴴ * F = 1) :
    Function.Injective (framedGate F : (Path → Bus B) → Gate B) := by
  intro U V h
  apply conditionalGate_injective
  have hL := liftedFrame_unitary (B := B) F hF
  have unframe (S : Path → Bus B) :
      (liftedFrame F)ᴴ * framedGate F S * liftedFrame F = conditionalGate S := by
    change (liftedFrame F)ᴴ * (liftedFrame F * conditionalGate S * (liftedFrame F)ᴴ) *
      liftedFrame F = _
    rw [← Matrix.mul_assoc _ _ (liftedFrame F)ᴴ, ← Matrix.mul_assoc _ _ (conditionalGate S),
      hL, Matrix.one_mul, Matrix.mul_assoc, hL, Matrix.mul_one]
  rw [← unframe U, ← unframe V, h]

private theorem framedGate_constant (F : Matter) (hF : Fᴴ * F = 1) (Q : Bus B) :
    framedGate F (fun _ => Q) = (1 : Matter) ⊗ₖ Q := by
  simp only [framedGate, conditionalGate_constant, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    mul_eq_one_comm.mp hF]

private theorem conditionalGate_readout_single (V : Path → Bus B) (ω : Matter)
    (i j : Label B) (p q : Path) :
    nativeMatterReadout (conditionalGate V) ω (Matrix.single i j 1) p q =
      ω p q * ((V q)ᴴ * V p) j i := by
  have hBlock (r s : Label B) : matterBlock (conditionalGate V) r s =
      Matrix.diagonal (fun p => V p r s) := by
    ext x y
    by_cases h : x = y <;> simp [matterBlock, conditionalGate, h]
  rw [nativeMatterReadout_single, Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [hBlock, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, Pi.star_apply]
  ring

private theorem framedGate_readout (F : Matter) (V : Path → Bus B) (ω : Matter) (X : Bus B) :
    nativeMatterReadout (framedGate F V) ω X =
      F * nativeMatterReadout (conditionalGate V) (Fᴴ * ω * F) X * Fᴴ := by
  let R : Gate B := liftedFrame F
  have hInput : Rᴴ * (ω ⊗ₖ X) * R = (Fᴴ * ω * F) ⊗ₖ X := by
    simp only [R, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  let W := conditionalGate V
  have hOutput : (R * W * Rᴴ) * (ω ⊗ₖ X) * (R * W * Rᴴ)ᴴ =
      R * (W * (Rᴴ * (ω ⊗ₖ X) * R) * Wᴴ) * Rᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  change partialTraceRight ((R * W * Rᴴ) * (ω ⊗ₖ X) * (R * W * Rᴴ)ᴴ) = _
  rw [hOutput, hInput]
  change partialTraceRight ((F ⊗ₖ (1 : Bus B)) * _ * (F ⊗ₖ (1 : Bus B))ᴴ) = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    HeadlineShadowGQFTExclusion.partialTraceRight_conj_left]
  rfl

variable [Nonempty B]

private abbrev commonOrder (V : Path → Bus B) :=
  ∃ Q : Bus B, ∀ p : Path, V p * orderProj 0 * (V p)ᴴ = Q

/-- Visibility of a pair in the (0,1) clock rectangle. Unitarity makes a
single rectangle sufficient to compare the two order images. -/
def FramePairVisible (ctx : QuantumContext B) (F : Matter) (p q : Path) : Prop :=
  ∃ n : ℕ, (Fᴴ * clockedMatter ctx 0 1 n * F) p q ≠ 0

/-- If the framed clocked source sees a pair of matter coordinates, signed
matter annihilation identifies the mediator order images at those coordinates. -/
theorem ctx_framed_order_images_eq (ctx : QuantumContext B) (H : Bus B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (F : Matter) (hF : Fᴴ * F = 1) (V : Path → Bus B) (hV : framedGate F V ∈ ctx.G)
    (p q : Path) (hSeen : FramePairVisible ctx F p q) :
    V p * orderProj 0 * (V p)ᴴ = V q * orderProj 0 * (V q)ᴴ := by
  let C := (V q)ᴴ * V p
  have hU (r : Path) : V r * (V r)ᴴ = 1 := by
    have he := (ctx.hG_unit _ hV).2
    rw [framedGate_adjoint, framedGate_mul F hF, ← framedGate_one (B := B) F hF] at he
    exact congrFun (framedGate_injective F hF he) r
  have hTriangular : C.BlockTriangular Prod.fst := by
    intro i j hij
    have hi : i.1 = 1 := by
      generalize h : i.1 = a at hij ⊢
      fin_cases a <;> simp_all
    have hj : j.1 = 0 := by
      generalize h : j.1 = a at hij ⊢
      fin_cases a <;> simp_all
    obtain ⟨n,hSeen⟩ := hSeen
    let X : Bus B := Matrix.single j i 1
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
      forbidden_single_kernel ctx H hk j i (fun h => (ne_of_lt hij) (congrArg Prod.fst h))
        (hCross i j (ne_of_gt hij))
    have hSupp (r s : Label B) (h : X r s ≠ 0) : r.1 = 0 ∧ s.1 = 1 := by
      by_contra ht
      apply h
      exact Matrix.single_apply_of_ne _ _ _ _ _ (fun e => ht
        ⟨(congrArg Prod.fst e.1.symm).trans hj, (congrArg Prod.fst e.2.symm).trans hi⟩)
    let M := clockedMatter ctx 0 1 n
    let Y := nativeMatterReadout (conditionalGate V) (Fᴴ * M * F) X
    have hRead : F * Y * Fᴴ = 0 := by
      have he := ctx_clock_right_supported_annihilation ctx _ hV X hX 0 1 hSupp n
      rwa [framedGate_readout] at he
    have h0 : Y = 0 := by
      calc
        Y = (Fᴴ * F) * Y * (Fᴴ * F) := by rw [hF, Matrix.one_mul, Matrix.mul_one]
        _ = Fᴴ * (F * Y * Fᴴ) * F := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hRead, Matrix.mul_zero, Matrix.zero_mul]
    have he := congrFun (congrFun h0 p) q
    change nativeMatterReadout (conditionalGate V) (Fᴴ * M * F)
      (Matrix.single j i 1) p q = 0 at he
    rw [conditionalGate_readout_single] at he
    exact (mul_eq_zero.mp he).resolve_left hSeen
  have hC : Cᴴ * C = 1 := by
    change ( (V q)ᴴ * V p)ᴴ * ((V q)ᴴ * V p) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc (V p)ᴴ, ← Matrix.mul_assoc (V q), hU q, Matrix.one_mul,
      mul_eq_one_comm.mp (hU p)]
  haveI := invertibleOfLeftInverse C Cᴴ hC
  have hTriAdjoint : Cᴴ.BlockTriangular Prod.fst := by
    rw [← Matrix.inv_eq_left_inv hC]
    exact Matrix.blockTriangular_inv_of_blockTriangular hTriangular
  have hOff (i j : Label B) (hij : i.1 ≠ j.1) : C i j = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · have he := hTriAdjoint (i := j) (j := i) h
      simpa only [Matrix.conjTranspose_apply, star_eq_zero] using he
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

/-- The active bit of the local letter in the common matter frame. -/
def activeBit (l : LocalLetter B) (p : Path) : Qubit :=
  match l with
  | .siteA _ => p.1
  | .siteB _ => p.2

private theorem ctx_commonOrder_extend (ctx : QuantumContext B) (H : Bus B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (F : Matter) (hF : Fᴴ * F = 1) (V : Path → Bus B) (hV : commonOrder V)
    (b : Path → Qubit) (U : Qubit → Bus B) (p q : Path) (hpq : b p ≠ b q)
    (hSeen : FramePairVisible ctx F p q)
    (hW : framedGate F (fun r => U (b r) * V r) ∈ ctx.G) :
    commonOrder (fun r => U (b r) * V r) := by
  obtain ⟨Q,hQ⟩ := hV
  have hImage (r : Path) : (U (b r) * V r) * orderProj 0 * (U (b r) * V r)ᴴ =
      U (b r) * Q * (U (b r))ᴴ := by
    calc
      _ = U (b r) * (V r * orderProj 0 * (V r)ᴴ) * (U (b r))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hQ r]
  have he := ctx_framed_order_images_eq ctx H hk hCross F hF _ hW p q hSeen
  rw [hImage, hImage] at he
  refine ⟨U (b p) * Q * (U (b p))ᴴ, fun r => ?_⟩
  rw [hImage]
  have hr : b r = b p ∨ b r = b q := by
    generalize hb : b r = v
    generalize hp : b p = x at hpq ⊢
    generalize hq : b q = y at hpq ⊢
    fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all
  rcases hr with h | h
  · rw [h]
  · rw [h, ← he]

/-- All signed backward terminal powers have one mediator-valued order
image when each admitted letter has one-bit control in a common frame and
the framed preparation sees a differing pair for each site. -/
theorem ctx_common_frame_backward_order (ctx : QuantumContext B) (H : Bus B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (F : Matter) (hF : Fᴴ * F = 1)
    (hSeenA : ∃ p q : Path, p.1 ≠ q.1 ∧ FramePairVisible ctx F p q)
    (hSeenB : ∃ p q : Path, p.2 ≠ q.2 ∧ FramePairVisible ctx F p q)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLetters : ∀ l ∈ word, ∃ U : Qubit → Bus B,
      l.toMatrix = framedGate F (fun p => U (activeBit l p))) :
    ∀ n : ℕ, ∃ Q : Bus B, ctx.Tᴴ ^ n * ((1 : Matter) ⊗ₖ orderProj 0) *
      (ctx.Tᴴ ^ n)ᴴ = (1 : Matter) ⊗ₖ Q := by
  have hCircuitMem (ls : List (LocalLetter B)) (hls : ∀ l ∈ ls, l.toMatrix ∈ ctx.G) :
      localCircuit ls ∈ ctx.G := by
    induction ls with
    | nil => exact ctx.hG_one
    | cons l ls ih =>
      exact ctx.hG_mul _ (ih (fun t ht => hls t (List.mem_cons_of_mem l ht)))
        _ (hls l List.mem_cons_self)
  have hStep (ls : List (LocalLetter B))
      (hls : ∀ l ∈ ls, l.toMatrix ∈ ctx.G)
      (hFrame : ∀ l ∈ ls, ∃ U : Qubit → Bus B,
        l.toMatrix = framedGate F (fun p => U (activeBit l p)))
      (V : Path → Bus B) (hV : framedGate F V ∈ ctx.G) (hOrder : commonOrder V) :
      ∃ S : Path → Bus B, framedGate F S = (localCircuit ls)ᴴ * framedGate F V ∧
        commonOrder S := by
    induction ls with
    | nil => exact ⟨V, by simp [localCircuit], hOrder⟩
    | cons l ls ih =>
      have hTail (t : LocalLetter B) (ht : t ∈ ls) := hls t (List.mem_cons_of_mem l ht)
      obtain ⟨S,hS,hCommon⟩ := ih hTail (fun t ht => hFrame t (List.mem_cons_of_mem l ht))
      obtain ⟨U,hU⟩ := hFrame l List.mem_cons_self
      have hSigned : l.toMatrixᴴ ∈ ctx.G := ctx.hG_adj _ (hls l List.mem_cons_self)
      have hSg : framedGate F S ∈ ctx.G := by
        rw [hS]
        exact ctx.hG_mul _ (ctx.hG_adj _ (hCircuitMem ls hTail)) _ hV
      have hSeen : ∃ p q, activeBit l p ≠ activeBit l q ∧ FramePairVisible ctx F p q := by
        cases l
        · exact hSeenA
        · exact hSeenB
      obtain ⟨p,q,hpq,hSee⟩ := hSeen
      let K (r : Path) := (U (activeBit l r))ᴴ * S r
      have he : framedGate F K = l.toMatrixᴴ * framedGate F S := by
        rw [hU, framedGate_adjoint, framedGate_mul F hF]
      refine ⟨K, ?_, ctx_commonOrder_extend ctx H hk hCross F hF _ hCommon
        (activeBit l) (fun c => (U c)ᴴ) p q hpq hSee (he ▸ ctx.hG_mul _ hSigned _ hSg)⟩
      rw [he, hS, localCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hPow (n : ℕ) : ∃ V : Path → Bus B, framedGate F V = ctx.Tᴴ ^ n ∧ commonOrder V := by
    induction n with
    | zero =>
      exact ⟨fun _ => 1, by rw [pow_zero, framedGate_one F hF], orderProj 0, by simp⟩
    | succ n ih =>
      obtain ⟨V,hV,hOrder⟩ := ih
      have hVg : framedGate F V ∈ ctx.G := by
        rw [hV]
        exact site_powers_admitted ctx _ ctx.hT_mem n
      obtain ⟨S,hS,hCommon⟩ := hStep word hG hLetters V hVg hOrder
      exact ⟨S, by rw [hS, hT, hV, pow_succ'], hCommon⟩
  intro n
  obtain ⟨V,hV,Q,hQ⟩ := hPow n
  refine ⟨Q, ?_⟩
  rw [← hV, ← framedGate_constant F hF (orderProj 0), framedGate_adjoint,
    framedGate_mul F hF, framedGate_mul F hF]
  exact (congrArg (framedGate F) (funext hQ)).trans (framedGate_constant F hF Q)

/-- The common-frame class is excluded for every finite bus and every
word length, including alternating noncommuting opposite-site controls. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_common_frame
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : Bus B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (F : Matter) (hF : Fᴴ * F = 1)
    (hSeenA : ∃ p q : Path, p.1 ≠ q.1 ∧ FramePairVisible ctx F p q)
    (hSeenB : ∃ p q : Path, p.2 ≠ q.2 ∧ FramePairVisible ctx F p q)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLetters : ∀ l ∈ word, ∃ U : Qubit → Bus B,
      l.toMatrix = framedGate F (fun p => U (activeBit l p))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_no_strict_b2_of_mediator_order_history ctx H hH hd hn hk hCross
    (ctx_common_frame_backward_order ctx H hk hCross F hF hSeenA hSeenB word hT hG hLetters)).elim

/-- Full cross-clock slices guarantee a visible Site-B pair in any product frame. -/
theorem ctx_framePairVisible_B (ctx : QuantumContext B)
    (hFull : matterClockSliceSubspace ctx 0 1 = ⊤)
    (P Q : QMat) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) :
    ∃ p q : Path, p.2 ≠ q.2 ∧ FramePairVisible ctx (P ⊗ₖ Q) p q := by
  by_contra hn
  let E : QMat := Matrix.single 1 0 1
  let C := Q * E * Qᴴ
  have hZero : C = 0 := by
    apply clockSlicePairing_injective_at_zero ctx 0 1 hFull
    intro n
    let M := clockedMatter ctx 0 1 n
    let R : Matter := ((1 : QMat) ⊗ₖ Qᴴ) * M * (1 ⊗ₖ Q)
    have hFrame : (P ⊗ₖ Q : Matter)ᴴ * M * (P ⊗ₖ Q) =
        (Pᴴ ⊗ₖ (1 : QMat)) * R * (P ⊗ₖ (1 : QMat)) := by
      rw [Matrix.conjTranspose_kronecker]
      change _ = _ * (((1 : QMat) ⊗ₖ Qᴴ) * M * (1 ⊗ₖ Q)) * _
      rw [← Matrix.mul_assoc (Pᴴ ⊗ₖ (1 : QMat)) _ ((1 : QMat) ⊗ₖ Q),
        ← Matrix.mul_assoc (Pᴴ ⊗ₖ (1 : QMat)) ((1 : QMat) ⊗ₖ Qᴴ) M,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_assoc ((Pᴴ ⊗ₖ Qᴴ) * M), ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    have hLeft : clockSlicePairing ((P ⊗ₖ Q : Matter)ᴴ * M * (P ⊗ₖ Q)) E = 0 := by
      ext r s
      change (siteBSlice _ r s * Matrix.single 1 0 (1 : ℂ)).trace = 0
      rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
      change ((P ⊗ₖ Q : Matter)ᴴ * M * (P ⊗ₖ Q)) (r,0) (s,1) = 0
      by_contra he
      exact hn ⟨(r,0), (s,1), (by decide : (0 : Qubit) ≠ 1), ⟨n,he⟩⟩
    rw [hFrame, clockSlicePairing_spectator] at hLeft
    have hRight : clockSlicePairing R E = clockSlicePairing M C := by
      ext r s
      change (siteBSlice R r s * E).trace = (siteBSlice M r s * C).trace
      rw [siteBSlice_active Qᴴ Q M]
      calc
        _ = (Qᴴ * (siteBSlice M r s * (Q * E))).trace := by simp only [Matrix.mul_assoc]
        _ = ((siteBSlice M r s * (Q * E)) * Qᴴ).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [C, Matrix.mul_assoc]
    rw [hRight] at hLeft
    let X := clockSlicePairing M C
    change Pᴴ * X * P = 0 at hLeft
    change X = 0
    have hPu := mul_eq_one_comm.mp hP
    calc
      X = (P * Pᴴ) * X * (P * Pᴴ) := by rw [hPu, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Pᴴ * X * P) * Pᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hLeft, Matrix.mul_zero, Matrix.zero_mul]
  have he : Qᴴ * C * Q = E := by
    dsimp only [C]
    rw [← Matrix.mul_assoc Qᴴ, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul,
      Matrix.mul_assoc, hQ, Matrix.mul_one]
  rw [hZero, Matrix.mul_zero, Matrix.zero_mul] at he
  have hEntry := congrFun (congrFun he (1 : Qubit)) (0 : Qubit)
  simp [E] at hEntry

private theorem swapPathMatrix_mul (X Y : Matter) :
    swapPathMatrix (X * Y) = swapPathMatrix X * swapPathMatrix Y :=
  (Matrix.submatrix_mul_equiv X Y _ (Equiv.prodComm Qubit Qubit) _).symm

private theorem swapPathMatrix_pow (X : Matter) (n : ℕ) :
    swapPathMatrix (X ^ n) = swapPathMatrix X ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, swapPathMatrix, Matrix.submatrix_one_equiv]
  | succ n ih => rw [pow_succ, pow_succ, swapPathMatrix_mul, ih]

private theorem swapPathMatrix_adjoint (X : Matter) :
    swapPathMatrix Xᴴ = (swapPathMatrix X)ᴴ := rfl

private theorem clockedMatter_swap (ctx : QuantumContext B) (a b : Qubit) (n : ℕ) :
    clockedMatter ctx.swap a b n = swapPathMatrix (clockedMatter ctx a b n) := by
  change (ctx.LB a ⊗ₖ ctx.LA a)^n * swapPathMatrix ctx.ω.matrix *
    ((ctx.LB b ⊗ₖ ctx.LA b)^n)ᴴ = swapPathMatrix (clockedMatter ctx a b n)
  simp only [clockedMatter, swapPathMatrix_mul, swapPathMatrix_pow, swapPathMatrix_adjoint,
    swapPathMatrix_kronecker]

/-- Full cross-clock slices on the swapped site guarantee a visible
Site-A pair in the same product frame used for Site B. -/
theorem ctx_framePairVisible_A (ctx : QuantumContext B)
    (hFull : matterClockSliceSubspace ctx.swap 0 1 = ⊤)
    (P Q : QMat) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) :
    ∃ p q : Path, p.1 ≠ q.1 ∧ FramePairVisible ctx (P ⊗ₖ Q) p q := by
  obtain ⟨p,q,hpq,n,he⟩ := ctx_framePairVisible_B ctx.swap hFull Q P hQ hP
  refine ⟨p.swap, q.swap, hpq, n, ?_⟩
  have hSwap : swapPathMatrix ((P ⊗ₖ Q : Matter)ᴴ * clockedMatter ctx 0 1 n * (P ⊗ₖ Q)) =
      (Q ⊗ₖ P : Matter)ᴴ * clockedMatter ctx.swap 0 1 n * (Q ⊗ₖ P) := by
    simp only [swapPathMatrix_mul, swapPathMatrix_adjoint, swapPathMatrix_kronecker,
      clockedMatter_swap]
  rw [← hSwap] at he
  exact he

/-- An IG/GI word controlled in a common product matter frame is excluded
at arbitrary depth on every finite nonempty bus. Its clock profile supplies
both source visibility hypotheses. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_common_product_frame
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
    (hLetters : ∀ l ∈ word, ∃ U : Qubit → Bus B,
      l.toMatrix = framedGate (P ⊗ₖ Q) (fun p => U (activeBit l p))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨hFullB,hFullA⟩ := profile_full_cross ctx hProfile
  have h01 : (0 : Qubit) ≠ 1 := by decide
  have hF : (P ⊗ₖ Q : Matter)ᴴ * (P ⊗ₖ Q) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hP, hQ,
      Matrix.one_kronecker_one]
  exact quantum_strict_b2_r2_iggi_nocross_not_gie_of_common_frame m ctx H hH hd hn
    hk hCross _ hF (ctx_framePairVisible_A ctx (hFullA _ _ h01) P Q hP hQ)
    (ctx_framePairVisible_B ctx (hFullB _ _ h01) P Q hP hQ) word hT hG hLetters

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossDualAnn
