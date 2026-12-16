import SixBirdsQGGR.Join.Siblings
import Mathlib.Tactic

/-! Route R4 (`ROUTE-EXT-OPERATIONAL-FRAME-TRANSFER`), Module 1:
Generic operational frames `(State, QVal, GVal, WVal, Op)`, frame maps
`(T, τ, R_Q, R_G, R_W)` with commutation laws, split-pair transfer,
strictness transfer via `Packages.strict_iff_pair_split`, named-comparison
and schedule transfer, finite intervention word induction, positive
factorization transfer (requiring surjective `T` and injective `R_Q`),
conditional membership transfer with side-certificate necessity, affine
witness rescaling, and explicit generic non-transfer counterexamples. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages

/-- Small-carrier operational frame with parent readouts `(q, g)`,
distinguishing observable `w`, and legal single-step interventions `step`. -/
structure OperationalFrame where
  State : Type
  QVal : Type
  GVal : Type
  WVal : Type
  Op : Type
  q : State → QVal
  g : State → GVal
  w : State → WVal
  step : Op → State → State

/-- Finite intervention word execution on an operational frame. -/
def OperationalFrame.run (F : OperationalFrame) : List F.Op → F.State → F.State
  | [], x => x
  | op :: u, x => F.run u (F.step op x)

/-- Structure-preserving operational frame map with independently established
commutation equations for parents, distinguishing readout, and legal interventions. -/
structure FrameMap (F F' : OperationalFrame) where
  T : F.State → F'.State
  τ : F.Op → F'.Op
  R_Q : F.QVal → F'.QVal
  R_G : F.GVal → F'.GVal
  R_W : F.WVal → F'.WVal
  comm_q : ∀ x, F'.q (T x) = R_Q (F.q x)
  comm_g : ∀ x, F'.g (T x) = R_G (F.g x)
  comm_w : ∀ x, F'.w (T x) = R_W (F.w x)
  comm_step : ∀ op x, T (F.step op x) = F'.step (τ op) (T x)

namespace FrameMap

/-- Finite intervention word transfer by induction on the word list. -/
theorem comm_run {F F' : OperationalFrame} (φ : FrameMap F F') :
    ∀ (u : List F.Op) (x : F.State),
      φ.T (F.run u x) = F'.run (u.map φ.τ) (φ.T x)
  | [], _ => rfl
  | op :: u, x => by
      simp only [OperationalFrame.run, List.map_cons]
      rw [φ.comm_run u (F.step op x), φ.comm_step op x]

/-- Readout commutation along any finite intervention word. -/
theorem comm_run_w {F F' : OperationalFrame} (φ : FrameMap F F')
    (u : List F.Op) (x : F.State) :
    F'.w (F'.run (u.map φ.τ) (φ.T x)) = φ.R_W (F.w (F.run u x)) := by
  rw [← φ.comm_run u x, φ.comm_w]

/-- Minimal pair-local split transfer: only separation on the actual
distinguishing pair is needed. -/
theorem splitPair_transfer_local {F F' : OperationalFrame} (φ : FrameMap F F')
    {x y : F.State} (hq : F.q x = F.q y) (hsep : φ.R_G (F.g x) ≠ φ.R_G (F.g y)) :
    SplitPair F'.q F'.g :=
  ⟨φ.T x, φ.T y, by rw [φ.comm_q, φ.comm_q, hq], by rw [φ.comm_g, φ.comm_g]; exact hsep⟩

/-- Split-pair transfer `(Q, G)` under injective `R_G`. -/
theorem splitPair_transfer_qg {F F' : OperationalFrame} (φ : FrameMap F F')
    (hs : SplitPair F.q F.g) (hinj : Function.Injective φ.R_G) :
    SplitPair F'.q F'.g := by
  rcases hs with ⟨x, y, hq, hg⟩
  exact φ.splitPair_transfer_local hq (fun h => hg (hinj h))

/-- Split-pair transfer `(G, Q)` under injective `R_Q`. -/
theorem splitPair_transfer_gq {F F' : OperationalFrame} (φ : FrameMap F F')
    (hs : SplitPair F.g F.q) (hinj : Function.Injective φ.R_Q) :
    SplitPair F'.g F'.q := by
  rcases hs with ⟨x, y, hg, hq⟩
  refine ⟨φ.T x, φ.T y, by rw [φ.comm_g, φ.comm_g, hg], ?_⟩
  rw [φ.comm_q, φ.comm_q]
  exact fun h => hq (hinj h)

/-- Strictness transfer via `Packages.strict_iff_pair_split` under injective `R_W`. -/
theorem strict_transfer {F F' : OperationalFrame} (φ : FrameMap F F')
    (hs : StrictObservable F.q F.g F.w) (hinj : Function.Injective φ.R_W) :
    StrictObservable F'.q F'.g F'.w := by
  rcases (strict_iff_pair_split F.q F.g F.w).mp hs with ⟨x, y, hp, hw⟩
  apply (strict_iff_pair_split F'.q F'.g F'.w).mpr
  refine ⟨φ.T x, φ.T y, ?_, ?_⟩
  · unfold pair at hp ⊢
    have hq : F.q x = F.q y := congrArg Prod.fst hp
    have hg : F.g x = F.g y := congrArg Prod.snd hp
    exact Prod.ext (by rw [φ.comm_q, φ.comm_q, hq]) (by rw [φ.comm_g, φ.comm_g, hg])
  · rw [φ.comm_w, φ.comm_w]
    exact fun h => hw (hinj h)

/-- Transfer of strictness together with non-factorization through a named
comparison and schedule under commuting readouts and injective `R_W`. -/
theorem strict_comparison_schedule_transfer {F F' : OperationalFrame} (φ : FrameMap F F')
    {C C' S S' : Type}
    (c : F.State → C) (c' : F'.State → C') (R_C : C → C')
    (s : F.State → S) (s' : F'.State → S') (R_S : S → S')
    (hc : ∀ x, c' (φ.T x) = R_C (c x))
    (hs : ∀ x, s' (φ.T x) = R_S (s x))
    (hstrict : StrictObservable F.q F.g F.w)
    (hcomp : SplitPair c F.w)
    (hsched : SplitPair s F.w)
    (hinj : Function.Injective φ.R_W) :
    StrictObservable F'.q F'.g F'.w ∧
      ¬ FactorsOnImage c' F'.w ∧ ¬ FactorsOnImage s' F'.w := by
  refine ⟨φ.strict_transfer hstrict hinj, ?_, ?_⟩
  · apply (not_factorsOnImage_iff_split c' F'.w).mpr
    rcases hcomp with ⟨x, y, hxy, hne⟩
    refine ⟨φ.T x, φ.T y, by rw [hc, hc, hxy], ?_⟩
    rw [φ.comm_w, φ.comm_w]
    exact fun h => hne (hinj h)
  · apply (not_factorsOnImage_iff_split s' F'.w).mpr
    rcases hsched with ⟨x, y, hxy, hne⟩
    refine ⟨φ.T x, φ.T y, by rw [hs, hs, hxy], ?_⟩
    rw [φ.comm_w, φ.comm_w]
    exact fun h => hne (hinj h)

/-- Positive factorization transfer (`G = f(Q)`): opposite direction from split
transfer, requiring destination coverage (`Surjective T`) and parent reflection
(`Injective R_Q`). -/
theorem factors_transfer_qg {F F' : OperationalFrame} (φ : FrameMap F F')
    (hfac : FactorsOnImage F.q F.g)
    (hsurj : Function.Surjective φ.T)
    (hinjQ : Function.Injective φ.R_Q) :
    FactorsOnImage F'.q F'.g := by
  rw [factorsOnImage_iff_fiberConstant] at hfac ⊢
  intro x' y' hq'
  rcases hsurj x' with ⟨x, rfl⟩
  rcases hsurj y' with ⟨y, rfl⟩
  rw [φ.comm_q, φ.comm_q] at hq'
  have hq : F.q x = F.q y := hinjQ hq'
  rw [φ.comm_g, φ.comm_g, hfac x y hq]

/-- Positive factorization transfer (`Q = f(G)`) under surjective `T` and injective `R_G`. -/
theorem factors_transfer_gq {F F' : OperationalFrame} (φ : FrameMap F F')
    (hfac : FactorsOnImage F.g F.q)
    (hsurj : Function.Surjective φ.T)
    (hinjG : Function.Injective φ.R_G) :
    FactorsOnImage F'.g F'.q := by
  rw [factorsOnImage_iff_fiberConstant] at hfac ⊢
  intro x' y' hg'
  rcases hsurj x' with ⟨x, rfl⟩
  rcases hsurj y' with ⟨y, rfl⟩
  rw [φ.comm_g, φ.comm_g] at hg'
  have hg : F.g x = F.g y := hinjG hg'
  rw [φ.comm_q, φ.comm_q, hfac x y hg]

/-- Transfer of a composite membership predicate requires separately supplying
all remaining certificate obligations (`ExtraCert'`). -/
theorem membership_transfer_conditional {F F' : OperationalFrame} (φ : FrameMap F F')
    {ExtraCert' : Prop}
    (hstrict : StrictObservable F.q F.g F.w)
    (hinj : Function.Injective φ.R_W)
    (hextra : ExtraCert') :
    StrictObservable F'.q F'.g F'.w ∧ ExtraCert' :=
  ⟨φ.strict_transfer hstrict hinj, hextra⟩

end FrameMap

/-- Non-degenerate real affine rescaling `w ↦ a * w + b` (`a ≠ 0`) is injective
and scales absolute contrasts by `|a|`. -/
theorem affine_injective {a b : ℝ} (ha : a ≠ 0) :
    Function.Injective (fun w : ℝ => a * w + b) := by
  intro x y h
  have h1 : a * x = a * y := add_right_cancel h
  exact mul_left_cancel₀ ha h1

theorem affine_gap_scale (a b w₁ w₂ : ℝ) :
    |(a * w₁ + b) - (a * w₂ + b)| = |a| * |w₁ - w₂| := by
  have h : (a * w₁ + b) - (a * w₂ + b) = a * (w₁ - w₂) := by ring
  rw [h, abs_mul]

/-! ### Explicit Generic Non-Transfer Counterexamples -/

/-- Simple two-state strict source frame: equal parents `(0, 0)`, distinct readout `false ≠ true`. -/
def strictBoolFrame : OperationalFrame where
  State := Bool
  QVal := Unit
  GVal := Unit
  WVal := Bool
  Op := Unit
  q _ := ()
  g _ := ()
  w b := b
  step _ b := b

theorem strictBoolFrame_strict :
    StrictObservable strictBoolFrame.q strictBoolFrame.g strictBoolFrame.w := by
  apply (strict_iff_pair_split _ _ _).mpr
  exact ⟨false, true, rfl, Bool.false_ne_true⟩

/-- Counterexample 1: collapsing the distinguishing readout (`R_W = const`)
destroys `StrictObservable`, even when `T` is surjective. -/
theorem counterexample_collapsed_readout :
    ∃ (F F' : OperationalFrame) (φ : FrameMap F F'),
      StrictObservable F.q F.g F.w ∧
      Function.Surjective φ.T ∧
      ¬ StrictObservable F'.q F'.g F'.w ∧
      FactorsOnImage (pair F'.q F'.g) F'.w := by
  let F' : OperationalFrame := {
    State := Bool, QVal := Unit, GVal := Unit, WVal := Unit, Op := Unit,
    q := fun _ => (), g := fun _ => (), w := fun _ => (), step := fun _ b => b
  }
  let φ : FrameMap strictBoolFrame F' := {
    T := id, τ := id, R_Q := id, R_G := id, R_W := fun _ => (),
    comm_q := fun _ => rfl, comm_g := fun _ => rfl,
    comm_w := fun _ => rfl, comm_step := fun _ _ => rfl
  }
  have hfac : FactorsOnImage (pair F'.q F'.g) F'.w :=
    ⟨fun _ => (), fun _ => rfl⟩
  refine ⟨strictBoolFrame, F', φ, strictBoolFrame_strict, Function.surjective_id, ?_, hfac⟩
  intro hst
  exact hst.2.2 hfac

/-- Counterexample 2: collapsing the parent map (`R_Q = const`) breaks positive
factorization transfer even when `T` is surjective and `R_G` is injective. -/
theorem counterexample_collapsed_parent :
    ∃ (F F' : OperationalFrame) (φ : FrameMap F F'),
      FactorsOnImage F.q F.g ∧
      Function.Surjective φ.T ∧
      Function.Injective φ.R_G ∧
      ¬ FactorsOnImage F'.q F'.g := by
  let F : OperationalFrame := {
    State := Bool, QVal := Bool, GVal := Bool, WVal := Unit, Op := Unit,
    q := id, g := id, w := fun _ => (), step := fun _ b => b
  }
  let F' : OperationalFrame := {
    State := Bool, QVal := Unit, GVal := Bool, WVal := Unit, Op := Unit,
    q := fun _ => (), g := id, w := fun _ => (), step := fun _ b => b
  }
  let φ : FrameMap F F' := {
    T := id, τ := id, R_Q := fun _ => (), R_G := id, R_W := id,
    comm_q := fun _ => rfl, comm_g := fun _ => rfl,
    comm_w := fun _ => rfl, comm_step := fun _ _ => rfl
  }
  refine ⟨F, F', φ, factorsOnImage_refl id, Function.surjective_id, Function.injective_id, ?_⟩
  apply (not_factorsOnImage_iff_split F'.q F'.g).mpr
  exact ⟨false, true, rfl, Bool.false_ne_true⟩

/-- Counterexample 3: an unreachable extra state in the destination breaks
positive factorization off `im(T)` even when `R_Q, R_G, R_W` are identities. -/
theorem counterexample_unreached_state :
    ∃ (F F' : OperationalFrame) (φ : FrameMap F F'),
      FactorsOnImage F.q F.g ∧
      Function.Injective φ.R_Q ∧
      Function.Injective φ.R_G ∧
      ¬ FactorsOnImage F'.q F'.g := by
  let F : OperationalFrame := {
    State := Fin 2, QVal := Fin 2, GVal := Fin 2, WVal := Unit, Op := Unit,
    q := id, g := id, w := fun _ => (), step := fun _ x => x
  }
  let F' : OperationalFrame := {
    State := Fin 3, QVal := Fin 2, GVal := Fin 2, WVal := Unit, Op := Unit,
    q := fun x => if x.val = 1 then 1 else 0,
    g := fun x => if x.val = 0 then 0 else 1,
    w := fun _ => (),
    step := fun _ x => x
  }
  let T : Fin 2 → Fin 3 := fun x => ⟨x.val, by omega⟩
  let φ : FrameMap F F' := {
    T := T, τ := id, R_Q := id, R_G := id, R_W := id,
    comm_q := fun x => by fin_cases x <;> rfl,
    comm_g := fun x => by fin_cases x <;> rfl,
    comm_w := fun _ => rfl,
    comm_step := fun _ _ => rfl
  }
  refine ⟨F, F', φ, factorsOnImage_refl id, Function.injective_id, Function.injective_id, ?_⟩
  apply (not_factorsOnImage_iff_split F'.q F'.g).mpr
  refine ⟨(0 : Fin 3), (2 : Fin 3), rfl, ?_⟩
  intro h
  have hv : ((0 : Fin 2) : ℕ) = ((1 : Fin 2) : ℕ) := congrArg Fin.val h
  omega

/-- Counterexample 4: equal passive records `(q, g, w)` under faithful bijections
`(T, R_Q, R_G, R_W)` do NOT force intervention compatibility (`step` can diverge in readout). -/
theorem counterexample_passive_equal_incompatible_intervention :
    ∃ (F F' : OperationalFrame)
      (T : F.State → F'.State) (R_Q : F.QVal → F'.QVal)
      (R_G : F.GVal → F'.GVal) (R_W : F.WVal → F'.WVal)
      (op : F.Op) (op' : F'.Op),
      Function.Bijective T ∧ Function.Bijective R_W ∧
      (∀ x, F'.q (T x) = R_Q (F.q x) ∧ F'.g (T x) = R_G (F.g x) ∧ F'.w (T x) = R_W (F.w x)) ∧
      (∃ x, F'.w (F'.step op' (T x)) ≠ R_W (F.w (F.step op x))) := by
  let F : OperationalFrame := {
    State := Bool, QVal := Bool, GVal := Bool, WVal := Bool, Op := Unit,
    q := id, g := id, w := id, step := fun _ b => b
  }
  let F' : OperationalFrame := {
    State := Bool, QVal := Bool, GVal := Bool, WVal := Bool, Op := Unit,
    q := id, g := id, w := id, step := fun _ b => !b
  }
  refine ⟨F, F', id, id, id, id, (), (),
    Function.bijective_id, Function.bijective_id,
    fun _ => ⟨rfl, rfl, rfl⟩, ⟨false, Bool.false_ne_true.symm⟩⟩

/-- Necessity of separate certificate requirements: even under an identity
`FrameMap` preserving `StrictObservable`, an auxiliary budget requirement
`cost ≤ cap` holding in the source (`2 ≤ 3`) can fail in the destination (`¬ 5 ≤ 3`). -/
theorem membership_extra_cert_necessary :
    ∃ (F F' : OperationalFrame) (φ : FrameMap F F') (cost cap cost' cap' : ℕ),
      StrictObservable F.q F.g F.w ∧
      Function.Injective φ.R_W ∧
      StrictObservable F'.q F'.g F'.w ∧
      cost ≤ cap ∧
      ¬ (StrictObservable F'.q F'.g F'.w ∧ cost' ≤ cap') := by
  let φ : FrameMap strictBoolFrame strictBoolFrame := {
    T := id, τ := id, R_Q := id, R_G := id, R_W := id,
    comm_q := fun _ => rfl, comm_g := fun _ => rfl,
    comm_w := fun _ => rfl, comm_step := fun _ _ => rfl
  }
  refine ⟨strictBoolFrame, strictBoolFrame, φ, 2, 3, 5, 3,
    strictBoolFrame_strict, Function.injective_id, strictBoolFrame_strict,
    by decide, ?_⟩
  intro h
  have : 5 ≤ 3 := h.2
  omega

end SixBirdsQGGR.Completion.Ext
