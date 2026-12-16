import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalPositiveWitness

/-! P6193 SOURCE ONLY, UNCOMPILED. Explicit original full-carrier erasure
transport, replacing P6181's false definitional-equality shortcuts. The complete
generic quantifiers and actual original row endpoints are retained. No lawfulness
of an erased-menu model is assumed, needed or asserted.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
namespace SixBirdsQGGR.Verdict.ConcreteSemantics.Closure
open SixBirdsQGGR.Verdict.ConcreteSemantics

/-- Only declared preparation selections and the Born menu may change here.
Every raw operational/source/core field is copied, with its actual dependent type.
This is data, not a record of assumed transport laws. -/
abbrev withInterface (m : Model) (d : Domain m.core) (qs : List (Query m.core)) : Model where
  core := m.core
  point := m.point
  domain := d
  referenceMediator := m.referenceMediator
  temporal := m.temporal
  temporalWord := m.temporalWord
  force := m.force
  spectral := m.spectral
  access := m.access
  pathSectorCount := m.pathSectorCount
  pathSector := m.pathSector
  generator := m.generator
  gravityCode := m.gravityCode
  duration := m.duration
  contextCount := m.contextCount
  contexts := m.contexts
  menu := qs
  capacity := m.capacity
abbrev eraseMenu (m : Model) : Model := withInterface m m.domain []
abbrev fullDomain (m : Model) : Model :=
  withInterface m ⟨none,none,none,m.domain.positiveOrder⟩ m.menu

/-- The background match is eliminated explicitly. Changing the unused Model
parameter of its generated matcher is NOT definitional equality. -/
theorem eraseMenu_allowedMediator_iff (m : Model)
    (rho : Density (Fin m.core.mediatorSize)) :
    allowedMediator (eraseMenu m) rho ↔ allowedMediator m rho := by
  constructor
  · rintro ⟨hs,hb,hp⟩
    refine ⟨hs,?_,hp⟩
    cases hbg : m.core.background <;>
      simpa only [eraseMenu,withInterface,hbg] using hb
  · rintro ⟨hs,hb,hp⟩
    refine ⟨hs,?_,hp⟩
    cases hbg : m.core.background <;>
      simpa only [eraseMenu,withInterface,hbg] using hb
theorem eraseMenu_allowed_iff (m : Model) (p : FrozenCarrier.Preparation m.core) :
    allowed (eraseMenu m) p ↔ allowed m p := by
  constructor
  · rintro ⟨ha,hb,hg⟩
    exact ⟨ha,hb,(eraseMenu_allowedMediator_iff m p.mediator).mp hg⟩
  · rintro ⟨ha,hb,hg⟩
    exact ⟨ha,hb,(eraseMenu_allowedMediator_iff m p.mediator).mpr hg⟩

/-- Actual allowed preparation maps retain all four raw fields. -/
def eraseMenuPreparationEquiv (m : Model) : Preparation m ≃ Preparation (eraseMenu m) where
  toFun p := ⟨p.val,(eraseMenu_allowed_iff m p.val).mpr p.property⟩
  invFun p := ⟨p.val,(eraseMenu_allowed_iff m p.val).mp p.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
theorem eraseMenu_preparation_val (m : Model) (p : Preparation m) :
    (eraseMenuPreparationEquiv m p).val=p.val := rfl
theorem eraseMenu_preparation (m : Model) : Preparation (eraseMenu m)=Preparation m := by
  change {p : FrozenCarrier.Preparation m.core // allowed (eraseMenu m) p}=
    {p : FrozenCarrier.Preparation m.core // allowed m p}
  apply congrArg (fun P : FrozenCarrier.Preparation m.core → Prop => {p // P p})
  funext p
  exact propext (eraseMenu_allowed_iff m p)

/-- Reached RAW objects are equal as sets, not merely cardinally isomorphic. -/
theorem eraseMenu_state (m : Model) : State (eraseMenu m)=State m := by
  ext X
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨(eraseMenuPreparationEquiv m).symm p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨eraseMenuPreparationEquiv m p,hp⟩
def eraseMenuStateEquiv (m : Model) : State m ≃ State (eraseMenu m) where
  toFun j := ⟨j.val,by
    obtain ⟨p,hp⟩ := j.property
    exact ⟨eraseMenuPreparationEquiv m p,hp⟩⟩
  invFun j := ⟨j.val,by
    obtain ⟨p,hp⟩ := j.property
    exact ⟨(eraseMenuPreparationEquiv m).symm p,hp⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
theorem eraseMenu_state_val (m : Model) (j : State m) :
    (eraseMenuStateEquiv m j).val=j.val := rfl
theorem eraseMenu_actualState (m : Model) (p : Preparation m) :
    eraseMenuStateEquiv m (actualState m p)=
      actualState (eraseMenu m) (eraseMenuPreparationEquiv m p) := Subtype.ext rfl
theorem eraseMenu_quantum (m : Model) (j : State m) :
    quantum (eraseMenu m) (eraseMenuStateEquiv m j)=quantum m j := rfl
theorem eraseMenu_geometryObject (m : Model) (X : Object m) :
    geometryObject (eraseMenu m) X=geometryObject m X := by
  delta geometryObject
  cases hb : m.core.background <;>
    simp only [eraseMenu,withInterface,hb]
theorem eraseMenu_geometry (m : Model) (j : State m) :
    geometry (eraseMenu m) (eraseMenuStateEquiv m j)=geometry m j :=
  eraseMenu_geometryObject m j.val

/-- Actual independently variable source seeds and prepare/read squares.
Only mediator admissibility needs the proved background-match transport. -/
def eraseMenuQuantumSeedEquiv (m : Model) : QuantumSeed m ≃ QuantumSeed (eraseMenu m) := Equiv.refl _
def eraseMenuGeometrySeedEquiv (m : Model) : GeometrySeed m ≃ GeometrySeed (eraseMenu m) where
  toFun p := ⟨p.val,(eraseMenu_allowedMediator_iff m p.val).mpr p.property⟩
  invFun p := ⟨p.val,(eraseMenu_allowedMediator_iff m p.val).mp p.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
theorem eraseMenu_source_prepare (m : Model) (a : QuantumSeed m) (b : GeometrySeed m) (u : Unit) :
    eraseMenuStateEquiv m ((sourcePlan m).prepare a b u)=
      (sourcePlan (eraseMenu m)).prepare (eraseMenuQuantumSeedEquiv m a)
        (eraseMenuGeometrySeedEquiv m b) u := Subtype.ext rfl
theorem eraseMenu_source_readA (m : Model) (a : QuantumSeed m) :
    (sourcePlan (eraseMenu m)).readA (eraseMenuQuantumSeedEquiv m a)=(sourcePlan m).readA a := rfl
theorem eraseMenu_source_readB (m : Model) (b : GeometrySeed m) :
    (sourcePlan (eraseMenu m)).readB (eraseMenuGeometrySeedEquiv m b)=(sourcePlan m).readB b := rfl

/-- Operational/source transports do not read domain or menu. Witnesses are
reconstructed; dependent matches on order and spectral source are evaluated. -/
theorem interface_generator (m : Model) (d : Domain m.core) (qs : List (Query m.core)) :
    GeneratorLaw (withInterface m d qs) ↔ GeneratorLaw m := by
  constructor <;> intro h c <;> exact h c
theorem interface_shared_word (m : Model) (d : Domain m.core) (qs : List (Query m.core)) :
    SharedWordLaw (withInterface m d qs) ↔ SharedWordLaw m := by
  constructor <;> rintro ⟨rest,e,ho,hword⟩ <;> exact ⟨rest,e,ho,hword⟩
theorem interface_attachment (m : Model) (d : Domain m.core) (qs : List (Query m.core)) :
    TemporalAttachmentLaw (withInterface m d qs) ↔ TemporalAttachmentLaw m := by
  delta TemporalAttachmentLaw
  cases ho : m.core.order with
  | shared rest e =>
    simpa only [withInterface,ho] using interface_shared_word m d qs
  | disjoint rho => simp only [withInterface,ho]
theorem interface_hybrid (m : Model) (d : Domain m.core) (qs : List (Query m.core)) :
    HybridCouplingLaw (withInterface m d qs) ↔ HybridCouplingLaw m := by
  delta HybridCouplingLaw
  cases hs : m.spectral.source <;> simp only [withInterface,hs]
theorem interface_source_hypotheses (r : Row) (m : Model) (d : Domain m.core)
    (qs : List (Query m.core)) :
    SourceHypotheses r (withInterface m d qs) ↔ SourceHypotheses r m := by
  constructor
  · rintro ⟨hs,hn,hg,ht,hh⟩
    refine ⟨hs,hn,(interface_generator m d qs).mp hg,?_,?_⟩
    · intro hk
      obtain ⟨hz,ha,hsep⟩ := ht hk
      exact ⟨hz,(interface_attachment m d qs).mp ha,hsep⟩
    · intro hk
      obtain ⟨hsp,hc⟩ := hh hk
      exact ⟨hsp,(interface_hybrid m d qs).mp hc⟩
  · rintro ⟨hs,hn,hg,ht,hh⟩
    refine ⟨hs,hn,(interface_generator m d qs).mpr hg,?_,?_⟩
    · intro hk
      obtain ⟨hz,ha,hsep⟩ := ht hk
      exact ⟨hz,(interface_attachment m d qs).mpr ha,hsep⟩
    · intro hk
      obtain ⟨hsp,hc⟩ := hh hk
      exact ⟨hsp,(interface_hybrid m d qs).mpr hc⟩
theorem interface_temporal_density (m : Model) (d : Domain m.core) (qs : List (Query m.core))
    (p : FrozenCarrier.Preparation m.core) :
    (temporalDensity (withInterface m d qs) p).matrix=(temporalDensity m p).matrix := rfl
theorem interface_temporal_selected (m : Model) (d : Domain m.core) (qs : List (Query m.core))
    (p : FrozenCarrier.Preparation m.core) (z : Process.Qubit) :
    temporalSelected (withInterface m d qs) p z=temporalSelected m p z := rfl
theorem interface_temporal_compatible (o : Tri) (m : Model) (d : Domain m.core)
    (qs : List (Query m.core)) :
    temporalCompatible o (withInterface m d qs) ↔ temporalCompatible o m := by
  cases o <;> rfl
theorem interface_observations (r : Row) (m : Model) (d : Domain m.core)
    (qs : List (Query m.core)) :
    ObsCompatible (withInterface m d qs) r ↔ ObsCompatible m r := by
  delta ObsCompatible
  rw [interface_temporal_compatible]
  rfl
theorem interface_operational_closure (m : Model) (d : Domain m.core) (qs : List (Query m.core)) :
    OperationalClosure (withInterface m d qs) ↔ OperationalClosure m := by
  constructor <;> intro h c X hX <;> exact h c X hX

theorem eraseMenu_admitted (r : Row) (m : Model) (h : admitted r m) : admitted r (eraseMenu m) := by
  refine ⟨h.1,(eraseMenu_allowed_iff m m.point).mpr h.2.1,
    (interface_operational_closure m m.domain []).mpr h.2.2.1,?_⟩
  intro q hq
  exact False.elim (List.not_mem_nil hq)
theorem eraseMenu_baseCompatible (r : Row) (m : Model) (h : baseCompatible r m) :
    baseCompatible r (eraseMenu m) :=
  ⟨eraseMenu_admitted r m h.1,(interface_source_hypotheses r m m.domain []).mpr h.2.1,
    (interface_observations r m m.domain []).mpr h.2.2⟩
theorem eraseMenu_mem_B (r : Row) (m : Model) (h : m∈B r) : eraseMenu m∈B r :=
  eraseMenu_baseCompatible r m h

/-- Preserve the original optional full-domain weakening: only selections are
lifted. The original background and positive-order restrictions remain. -/
theorem fullDomain_allowedMediator (m : Model) (rho : Density (Fin m.core.mediatorSize))
    (h : allowedMediator m rho) : allowedMediator (fullDomain m) rho := by
  rcases h with ⟨_hs,hb,hp⟩
  refine ⟨trivial,?_,hp⟩
  cases hbg : m.core.background <;> simpa only [fullDomain,withInterface,hbg] using hb
theorem fullDomain_allowed (m : Model) (p : FrozenCarrier.Preparation m.core)
    (h : allowed m p) : allowed (fullDomain m) p :=
  ⟨trivial,trivial,fullDomain_allowedMediator m p.mediator h.2.2⟩
theorem fullDomain_baseCompatible (r : Row) (m : Model) (h : baseCompatible r m) :
    baseCompatible r (fullDomain m) := by
  refine ⟨⟨h.1.1,fullDomain_allowed m m.point h.1.2.1,
    (interface_operational_closure m _ m.menu).mpr h.1.2.2.1,?_⟩,
    (interface_source_hypotheses r m _ m.menu).mpr h.2.1,
    (interface_observations r m _ m.menu).mpr h.2.2⟩
  intro q hq
  have hh := h.1.2.2.2 q hq
  cases q <;> exact hh
theorem fullDomain_mem_B (r : Row) (m : Model) (h : m∈B r) : fullDomain m∈B r :=
  fullDomain_baseCompatible r m h

/-- Empty tables cannot recognize unequal complete Q values. The two states
used here are actual erasure images, not old-state terms passed at a new type. -/
theorem eraseMenu_not_recognizesQuantum (m : Model)
    (hsplit : ∃ j k : State m,quantum m j≠quantum m k) : ¬ RecognizesQuantum (eraseMenu m) := by
  rintro ⟨decode,hd⟩
  obtain ⟨j,k,hjk⟩ := hsplit
  let ej := eraseMenuStateEquiv m j
  let ek := eraseMenuStateEquiv m k
  have htab :
      (fun i : Fin (eraseMenu m).menu.length => queryValue (eraseMenu m) ((eraseMenu m).menu.get i) ej)=
      (fun i => queryValue (eraseMenu m) ((eraseMenu m).menu.get i) ek) :=
    funext (fun i => i.elim0)
  apply hjk
  calc
    quantum m j=quantum (eraseMenu m) ej := (eraseMenu_quantum m j).symm
    _=decode (fun i => queryValue (eraseMenu m) ((eraseMenu m).menu.get i) ej) := (hd ej).symm
    _=decode (fun i => queryValue (eraseMenu m) ((eraseMenu m).menu.get i) ek) := congrArg decode htab
    _=quantum (eraseMenu m) ek := hd ek
    _=quantum m k := eraseMenu_quantum m k

theorem label_needs_recognition (r : Row) (m : Model) (ell : Label)
    (hl : certificate r ell m) : RecognizesQuantum m ∨ ForeclosurePredicate r := by
  cases ell with
  | join =>
    rcases hl with ⟨_,a,d,hm,hn,hs,hp,hprobe,hsrc,hpc,hrc,hpaid,hu,hd,hq,hrest⟩
    exact Or.inl hq
  | shadowQ => exact Or.inl hl.2.2.2.1
  | shadowG => exact Or.inl hl.2.2.2.1
  | foreclosure => exact Or.inr hl
theorem all_labels_fail_of_no_recognition (r : Row) (m : Model)
    (hrec : ¬ RecognizesQuantum m) (hfore : ¬ ForeclosurePredicate r) :
    ∀ ell : Label,¬ certificate r ell m := by
  intro ell hl
  exact (label_needs_recognition r m ell hl).elim hrec hfore
theorem unclassified_of_nondegenerate (r : Row) (m : Model) (hm : baseCompatible r m)
    (hsplit : ∃ j k : State m,quantum m j≠quantum m k) (hfore : ¬ ForeclosurePredicate r) :
    eraseMenu m∈B r ∧ ∀ ell,¬ certificate r ell (eraseMenu m) :=
  ⟨eraseMenu_baseCompatible r m hm,
    all_labels_fail_of_no_recognition r (eraseMenu m) (eraseMenu_not_recognizesQuantum m hsplit) hfore⟩
theorem not_covered_of_nondegenerate (r : Row) (m : Model) (hm : baseCompatible r m)
    (hsplit : ∃ j k : State m,quantum m j≠quantum m k) (hfore : ¬ ForeclosurePredicate r) :
    ¬ semantics.Covered r := by
  intro hc
  obtain ⟨hmem,hnone⟩ := unclassified_of_nondegenerate r m hm hsplit hfore
  obtain ⟨ell,hell⟩ := hc (eraseMenu m) hmem
  exact hnone ell hell
theorem not_foreclosure_of_member (r : Row) (c : Model) (hw : refinementFamily.Within c)
    (hc : LawfulCompatible r c) : ¬ ForeclosurePredicate r := fun h => h.2 c hw hc

/-! Actual full AB / normalized complex target / coherent positive-M instance.
The original accepted lawful model alone refutes row-level foreclosure. -/
def positiveUnclassified : Model := eraseMenu PositivePackage.Frame.model
theorem actual_preparation_space : Preparation positiveUnclassified=Preparation PositivePackage.Frame.model :=
  eraseMenu_preparation PositivePackage.Frame.model
theorem actual_state_space : State positiveUnclassified=State PositivePackage.Frame.model :=
  eraseMenu_state PositivePackage.Frame.model
theorem actual_full_readouts_unchanged (p : Preparation PositivePackage.Frame.model) :
    (actualState positiveUnclassified (eraseMenuPreparationEquiv PositivePackage.Frame.model p)).val=
      (actualState PositivePackage.Frame.model p).val ∧
    quantum positiveUnclassified (actualState positiveUnclassified (eraseMenuPreparationEquiv PositivePackage.Frame.model p))=
      quantum PositivePackage.Frame.model (actualState PositivePackage.Frame.model p) ∧
    geometry positiveUnclassified (actualState positiveUnclassified (eraseMenuPreparationEquiv PositivePackage.Frame.model p))=
      geometry PositivePackage.Frame.model (actualState PositivePackage.Frame.model p) := by
  refine ⟨rfl,?_,?_⟩
  · exact (congrArg (quantum (eraseMenu PositivePackage.Frame.model))
      (eraseMenu_actualState PositivePackage.Frame.model p)).symm.trans
        (eraseMenu_quantum PositivePackage.Frame.model (actualState PositivePackage.Frame.model p))
  · exact (congrArg (geometry (eraseMenu PositivePackage.Frame.model))
      (eraseMenu_actualState PositivePackage.Frame.model p)).symm.trans
        (eraseMenu_geometry PositivePackage.Frame.model (actualState PositivePackage.Frame.model p))
theorem actual_compatible : positiveUnclassified∈B PositivePackage.Physics.row :=
  eraseMenu_mem_B _ _ PositivePackage.Core.actual_compatible
theorem actual_original_lawful_member : LawfulCompatible PositivePackage.Physics.row PositivePackage.Frame.model :=
  ⟨PositivePackage.Core.actual_compatible,PositivePackage.Core.package,PositivePackage.Core.actual_BaseLawful⟩
theorem actual_not_foreclosure : ¬ ForeclosurePredicate PositivePackage.Physics.row :=
  not_foreclosure_of_member _ _ PositivePackage.Core.actual_within_original_family actual_original_lawful_member
theorem actual_quantum_split : ∃ j k : State PositivePackage.Frame.model,
    quantum PositivePackage.Frame.model j≠quantum PositivePackage.Frame.model k := by
  obtain ⟨j,k,_hg,hq⟩ := PositivePackage.Core.sibling_geometry_split
  exact ⟨j,k,hq⟩
theorem actual_not_recognizesQuantum : ¬ RecognizesQuantum positiveUnclassified :=
  eraseMenu_not_recognizesQuantum _ actual_quantum_split
theorem actual_all_labels_fail : ∀ ell : Label,¬ certificate PositivePackage.Physics.row ell positiveUnclassified :=
  all_labels_fail_of_no_recognition _ _ actual_not_recognizesQuantum actual_not_foreclosure
theorem actual_not_covered : ¬ semantics.Covered PositivePackage.Physics.row :=
  not_covered_of_nondegenerate _ _ PositivePackage.Core.actual_compatible actual_quantum_split actual_not_foreclosure
theorem actual_secondary_unclassified : semantics.SecondaryFlag PositivePackage.Physics.row .unclassifiedModel :=
  actual_not_covered
theorem actual_no_conclusive (ell : Label) : ¬ semantics.Primary PositivePackage.Physics.row (.conclusive ell) :=
  fun h => actual_not_covered h.2.2.1
theorem actual_report_not_conclusive (ell : Label) : semantics.report PositivePackage.Physics.row≠.conclusive ell :=
  fun h => actual_no_conclusive ell ((semantics.report_eq_iff _ _).mp h)

end SixBirdsQGGR.Verdict.ConcreteSemantics.Closure
end

