import SixBirdsQGGR.Verdict.Positive.Recognition

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Packages

/-- Sections on a reached set can be chosen to fix a specified family
exactly when no two distinct members there have the same readout.
Only the sufficient direction is needed. -/
theorem lift_fixed {A X : Type} (q : A → X) (F : Set A) (hf : Set.InjOn q F) :
    ∃ lift : Set.range q → A, (∀ a, q (lift a) = a.val) ∧
      ∀ j ∈ F, lift ⟨q j,j,rfl⟩ = j := by
  let pick (a : Set.range q) : A :=
    if h : ∃ j ∈ F, q j = a.val then h.choose else a.property.choose
  refine ⟨pick,?_,?_⟩
  · intro a
    unfold pick
    split
    · next h => exact h.choose_spec.2
    · exact a.property.choose_spec
  · intro j hj
    have h : ∃ k ∈ F, q k = q j := ⟨j,hj,rfl⟩
    rw [show pick ⟨q j,j,rfl⟩ = h.choose by unfold pick; rw [dif_pos h]]
    exact hf h.choose_spec.1 hj h.choose_spec.2

theorem formedA_inj : Set.InjOn (quantum candidate) (formedA candidate) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _
  rw [sample_eta p,sample_eta q,hp,hq]

theorem formedB_inj : Set.InjOn (geometry candidate) (formedB candidate) := by
  rintro _ ⟨p,_,_,hp,rfl⟩ _ ⟨q,_,_,hq,rfl⟩ h
  have he (r : Seed) : actualState candidate r = realized r.val.mediator :=
    congrArg (actualState candidate) (sample_eta r)
  rw [he p,he q] at h ⊢
  have hd := input_from_geometry h
  apply congrArg realized
  have uniq (a b : Density Addr) (e : a.matrix = b.matrix) : a = b := by
    cases a; cases b; cases e; rfl
  apply uniq; ext i k
  by_cases hik : i = k
  · subst k; exact hd i
  · exact (hp i k hik).trans (hq i k hik).symm

/-- Assembly uses the F51 field assignments of DirectAndOrderWitnesses.lean
L1552–1591, SHA-256 3e1ad15369fe1259d513ce6c405f4bbe220819db3c40f11b2ba6b6a93bc86039.
Here the dephasing action and both lifts have to be supplied on the
actual reached model, independently of any verdict or dynamics claim. -/
theorem assemble (m : Model) (ha : Set.InjOn (quantum m) (formedA m))
    (hb : Set.InjOn (geometry m) (formedB m))
    (hc : ∀ j : State m, ∃ k : State m, k.val = dephaseObject m j.val) :
    ∃ d : Package m, BaseLawful m d := by
  obtain ⟨liftA, hliftA_sec, hliftA_formed⟩ := lift_fixed _ _ ha
  obtain ⟨liftB, hliftB_sec, hliftB_formed⟩ := lift_fixed _ _ hb
  let act : Unit → State m → State m := fun _ j => (hc j).choose
  have hact_val (j : State m) : (act () j).val = dephaseObject m j.val := (hc j).choose_spec
  let liftR : Set.range (represented m) → State m := fun r => Classical.choose r.property
  let pkg : Package m := {
    laws := {
      qU := represented m, interpretA := id, observeA := quantum m,
      interpretB := id, observeB := geometry m, πA := quantumObject m, πB := geometryObject m,
      routeUA := dephaseObject m, routeUB := dephaseObject m, routeA := id, routeB := id,
      claimA := Sum.inl, claimB := Sum.inr, statusA := quantumAnswer, statusB := geometryAnswer m,
      statusU := claimAnswer m, translateA := fun f => f ∘ quantum m,
      translateB := fun f => f ∘ geometry m,
      parentFormed := (∀ j ∈ formedA m, liftA ⟨quantum m j, j, rfl⟩ = j) ∧
        (∀ j ∈ formedB m, liftB ⟨geometry m j, j, rfl⟩ = j),
      rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim m) ∧
        Function.Injective (Sum.inr : GeometryQuestion m → Claim m) ∧
        (∀ a b, (Sum.inl a : Claim m) ≠ Sum.inr b),
      residualPasses := fun _ : Unit => ∀ j,
        quantumObject m (dephaseObject m j.val) = quantum m j ∧
        geometryObject m (dephaseObject m j.val) = geometry m j }
    liftA := liftA, liftB := liftB, liftR := liftR,
    formedA := formedA m, formedB := formedB m, formedR := Set.univ,
    action := act, routeWordA := [()], routeWordB := [()],
    regimeDescription := "Shared order with a six-stage mediator and fixed matter", auditEntries := [48,7,9,2] }
  have hlaw : BaseLawful m pkg := by
    have hER (j : State m) : pkg.ER j = j := Subtype.ext (Classical.choose_spec
      (show represented m j ∈ Set.range (represented m) from ⟨j, rfl⟩))
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hact_val⟩,
      ⟨hliftA_sec, hliftB_sec, fun r => Classical.choose_spec r.property⟩,
      ⟨hliftA_formed, hliftB_formed, fun j _ => hER j⟩,
      ⟨⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨⟨hliftA_formed, hliftB_formed⟩,
          ⟨quantumObject_dephaseObject m, geometryObject_dephaseObject m⟩,
          ⟨fun _ => rfl, fun _ => rfl⟩,
          ⟨Sum.inl_injective, Sum.inr_injective, by intro a b h; cases h⟩,
          fun _ j => comparison_parent_return m j⟩⟩,
      ⟨fun j => (hact_val j).symm, fun j => (hact_val j).symm⟩,
      by change ("Shared order with a six-stage mediator and fixed matter" : String) ≠ "" ∧ ([48,7,9,2] : List ℕ) ≠ []; decide,
      fun j => by rw [hER]; exact ⟨rfl, rfl⟩⟩
  exact ⟨pkg,hlaw⟩

theorem lawful : ∃ d : Package candidate, BaseLawful candidate d :=
  assemble _ formedA_inj formedB_inj dephase_action

theorem shadow : ShadowGPredicate candidate :=
  ⟨geometry_factor, lawful, all_dynamics, recognition.1, recognition.2, preparation_return⟩

