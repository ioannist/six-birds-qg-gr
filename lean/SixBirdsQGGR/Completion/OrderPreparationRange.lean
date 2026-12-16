import SixBirdsQGGR.Completion.CheckedAssayCoverage
import SixBirdsQGGR.Completion.CheckedNewtonModel
import SixBirdsQGGR.Verdict.Instances

/-! The fixed-point argument is related to
HeadlineShadowGDomain.constant_order_diagonal. Here matching alone is
enough. We extract a reachable diagonal preparation with its own
normalized target, without constant-order or base-lawfulness assumptions. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay.Capability
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Process Mediation Packages Mediation.FixedMediatorWords RowWitnesses RowTransports
open Earned


def fixed (m : Model) : Model :=
  {m with domain := {m.domain with mediator := some m.point.mediator}}

def Coherent (m : Model) : Prop :=
  diagonalControl (FrozenCarrier.orderControl m.core m.point).matrix ≠
    (FrozenCarrier.orderControl m.core m.point).matrix

def CanDephase (m : Model) : Prop :=
  ∃ p : Preparation m,
    diagonalControl (FrozenCarrier.orderControl m.core p.val).matrix =
      (FrozenCarrier.orderControl m.core p.val).matrix

theorem matching_diagonal (m : Model) (d : Package m) (hm : Matching m d)
    (hp : allowed m m.point) : CanDephase m := by
  let j := actualState m ⟨m.point,hp⟩
  let k := d.action () j
  have hL : d.L = represented m := hm.2.2.2.2.1
  have he : d.L k = dephaseObject m (d.L j) := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j
  rw [hL] at he
  have h : k.val.2 = dephase j.val.2 := congrArg Prod.snd he
  have hi : dephase k.val.2 = k.val.2 := by rw [h, dephase_idempotent]
  obtain ⟨p,hp'⟩ := k.property
  rw [← hp'] at hi
  change dephase (switch p.val.target (FrozenCarrier.orderControl m.core p.val).matrix) =
    switch p.val.target (FrozenCarrier.orderControl m.core p.val).matrix at hi
  rw [dephase_switch] at hi
  exact ⟨p,switch_injective _ p.val.target_normalized hi⟩

theorem fixed_obstruction (m : Model) (hc : Coherent m) :
    ¬ CanDephase (fixed m) := by
  rintro ⟨p,hp⟩
  have he : p.val.mediator = m.point.mediator := p.property.2.2.1
  have ho : FrozenCarrier.orderControl (fixed m).core p.val =
      FrozenCarrier.orderControl m.core m.point := by
    change FrozenCarrier.orderControl m.core p.val = _
    unfold FrozenCarrier.orderControl
    cases m.core.order <;> simp only [he]
  rw [ho] at hp
  exact hc hp

theorem fixed_admitted (r : Row) (m : Model) (h : admitted r m) :
    admitted r (fixed m) :=
  ⟨h.1, ⟨h.2.1.1,h.2.1.2.1,rfl,h.2.1.2.2.2⟩, h.2.2⟩

theorem fixed_labels (r q : Row) (m : Model) (h : admitted r m) (hc : Coherent m)
    (ell : Label) :
    certificate q ell (fixed m) ↔ ell = .foreclosure ∧ q.mechanism = .direct := by
  have impossible (d : Package (fixed m)) (hd : Matching (fixed m) d) : False :=
    fixed_obstruction m hc (matching_diagonal _ d hd (fixed_admitted r m h).2.1)
  cases ell with
  | join =>
    constructor
    · rintro ⟨_,_,d,hd,_⟩
      exact (impossible _ hd).elim
    · rintro ⟨he,_⟩; cases he
  | shadowQ | shadowG =>
    constructor
    · rintro ⟨_,⟨d,hd⟩,_⟩
      exact (impossible d hd.1).elim
    · rintro ⟨he,_⟩; cases he
  | foreclosure =>
    simpa only [true_and,eq_self] using Instances.foreclosure_iff_direct q

#print axioms matching_diagonal
#print axioms fixed_labels

end SixBirdsQGGR.Completion.Assay.Capability
