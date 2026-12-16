import SixBirdsQGGR.Verdict.HeadlineDisjointScope
import SixBirdsQGGR.Verdict.OriginalTargetFibre

/-! Original headline SHADOW_G has a fixed target and an independently
selectable quantum mediator. Neither a singleton mediator nor a diagonal
classical or Newton–Cartan preparation background can supply the certificate. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGDomain
open ConcreteSemantics Packages Process

/-- Every lawful reached comparison makes the order source diagonal if that
source was constant throughout the admitted preparations. -/
theorem constant_order_diagonal (r : Row) (m : Model)
    (h : LawfulCompatible r m)
    (constant : ∀ p : Preparation m,
      FrozenCarrier.orderControl m.core p.val = FrozenCarrier.orderControl m.core m.point) :
    diagonalControl (FrozenCarrier.orderControl m.core m.point).matrix =
      (FrozenCarrier.orderControl m.core m.point).matrix := by
  obtain ⟨hm, d, hd⟩ := h
  let j := actualState m ⟨m.point, hm.1.2.1⟩
  let k := runWord d.action d.routeWordA j
  have matched := hd.1
  have hL : d.L = represented m := matched.2.2.2.2.1
  have hroute : d.laws.routeUA = dephaseObject m := matched.2.2.2.2.2.2.2.1
  have hk := hd.2.2.2.2.1.1 j
  change d.laws.routeUA (d.L j) = d.L k at hk
  rw [hL, hroute] at hk
  have hphase : dephase k.val.2 = k.val.2 := by
    have he := congrArg Prod.snd hk.symm
    change k.val.2 = dephase j.val.2 at he
    rw [he, dephase_idempotent]
  obtain ⟨q, hq⟩ := k.property
  rw [← hq] at hphase
  change dephase (switch q.val.target (FrozenCarrier.orderControl m.core q.val).matrix) =
    switch q.val.target (FrozenCarrier.orderControl m.core q.val).matrix at hphase
  rw [constant q, dephase_switch] at hphase
  exact switch_injective q.val.target q.val.target_normalized hphase

/-- A fixed mediator preparation makes the order source constant even when
the actual source is shared, and the headline temporal guard forbids it. -/
theorem lawful_headline_mediator_free (kappa : Comparator) (m : Model)
    (h : LawfulCompatible (OriginalDisjointControl.row kappa) m) : m.domain.mediator = none := by
  cases chosen : m.domain.mediator with
  | none => rfl
  | some fixed =>
    have at_point := h.1.1.2.1.2.2.1
    change selected m.domain.mediator m.point.mediator at at_point
    rw [chosen] at at_point
    have constant (p : Preparation m) :
        FrozenCarrier.orderControl m.core p.val = FrozenCarrier.orderControl m.core m.point := by
      have selectedP : selected m.domain.mediator p.val.mediator := p.property.2.2.1
      rw [chosen] at selectedP
      have same : p.val.mediator = m.point.mediator :=
        (show p.val.mediator = fixed from selectedP).trans
          (show m.point.mediator = fixed from at_point).symm
      unfold FrozenCarrier.orderControl
      cases m.core.order <;> simp only [same]
    have hd := constant_order_diagonal _ m h constant
    have ht := h.1.2.1.2.2.2.1 (by change (Tri.pos : Tri) ≠ .unknown; decide)
    exact (HeadlineDisjointScope.diagonal_order_not_positive m ht.1 ht.2.2 hd h.1.2.2.2.2.1).elim

private theorem shared_diagonal_control (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hs : m.core.order = .shared rest e)
    (hoff : ∀ a b, a ≠ b → m.point.mediator.matrix a b = 0) :
    diagonalControl (FrozenCarrier.orderControl m.core m.point).matrix =
      (FrozenCarrier.orderControl m.core m.point).matrix := by
  unfold FrozenCarrier.orderControl
  rw [hs]
  ext c d
  by_cases hcd : c = d
  · subst d
    simp [diagonalControl]
  · simp only [diagonalControl, Matrix.diagonal_apply, if_neg hcd]
    change 0 = ∑ s : Fin rest, m.point.mediator.matrix (e.symm (c,s)) (e.symm (d,s))
    symm
    exact Finset.sum_eq_zero fun s _ => hoff _ _ (fun eq => hcd (congrArg Prod.fst (e.symm.injective eq)))

theorem compatible_shared_headline_background (kappa : Comparator) (m : Model)
    (hm : m ∈ B (OriginalDisjointControl.row kappa)) (hs : SharedWordLaw m) :
    m.core.background = .quantum ∨ m.core.background = .qft := by
  obtain ⟨rest, e, shared, _⟩ := hs
  have ht := hm.2.1.2.2.2.1 (by change (Tri.pos : Tri) ≠ .unknown; decide)
  have reject (hoff : ∀ a b, a ≠ b → m.point.mediator.matrix a b = 0) : False :=
    HeadlineDisjointScope.diagonal_order_not_positive m ht.1 ht.2.2
      (shared_diagonal_control m e shared hoff) hm.2.2.2.2.1
  have allowed_bg := hm.1.2.1.2.2.2.1
  change (match m.core.background with
    | .classical | .nc _ => ∀ a b, a ≠ b → m.point.mediator.matrix a b = 0
    | _ => True) at allowed_bg
  cases hbg : m.core.background with
  | classical => exact (reject (by simpa only [hbg] using allowed_bg)).elim
  | nc data => exact (reject (by simpa only [hbg] using allowed_bg)).elim
  | quantum => exact Or.inl rfl
  | qft => exact Or.inr rfl

/-- Necessary preparation and background conditions for every literal headline
geometry shadow. The label and model universe are the original ones. -/
theorem headline_shadowG_domain (kappa : Comparator) (m : Model)
    (hm : m ∈ B (OriginalDisjointControl.row kappa)) (hg : ShadowGPredicate m) :
    m.domain.mediator = none ∧ (∃ target, m.domain.target = some target) ∧
      (m.core.background = .quantum ∨ m.core.background = .qft) := by
  have hs := HeadlineDisjointScope.headline_certificate_has_shared_word kappa m hm .shadowG hg
  let p : Preparation m := ⟨m.point, hm.1.2.1⟩
  exact ⟨lawful_headline_mediator_free kappa m ⟨hm, hg.2.1⟩,
    ((TargetFibre.static_descent_iff m p).mp hg.1).1,
    compatible_shared_headline_background kappa m hm hs⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGDomain
