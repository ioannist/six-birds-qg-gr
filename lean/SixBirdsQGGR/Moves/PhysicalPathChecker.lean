import SixBirdsQGGR.Moves.PathChecker
import SixBirdsQGGR.Moves.SpanWordCoverage

/-! P4530 SOURCE ONLY / UNQUALIFIED. Rational data checks actual forward
execute/admitB in either chronological orientation, then terminal-fixed weighted
isomorphism. Metadata/row ordering are not physical invariants. No Span, iso
proof or CONNECT law is a record field. Root owns all compilation/acceptance. -/
namespace SixBirdsQGGR.Moves.PhysicalPathChecker
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
namespace F
export FreshEquivariantGenerators (Move Primitive Span execute? admitB)
end F
namespace S
export SpanWordCoverage (SpanPath)
end S
abbrev Step := PathChecker.Step
abbrev Record := PathChecker.Record
attribute [local instance 2000] SpanWordCoverage.spanQuiver

/-- Resolve execution at the actual forward source; BOTH admission and matching
refer to that SAME computed output. This cannot certify a different executor. -/
def orientedCheck (a : Data) (m : F.Move) (b : Data) : Bool :=
  match F.execute? a m with
  | none => false
  | some out => F.admitB a m out && weightedIsoB out b

def stepCheck (g : Data) (s : Step) : Bool :=
  LegalSymmetricWords.legalB s.target &&
    (if s.reverse then orientedCheck s.target s.move g else orientedCheck g s.move s.target)

def walkCheck (g : Data) (ss : List Step) : Bool :=
  (ss.foldr (fun s tail current => stepCheck current s && tail s.target) (fun _ : Data => true)) g

theorem walkCheck_nil (g : Data) : walkCheck g []=true := rfl
theorem walkCheck_cons (g : Data) (s : Step) (ss : List Step) :
    walkCheck g (s::ss)=(stepCheck g s && walkCheck s.target ss) := rfl

def check (g h : Data) (r : Record) : Bool :=
  LegalSymmetricWords.legalB g && LegalSymmetricWords.legalB h && walkCheck g r.steps &&
    weightedIsoB (PathChecker.endpoint g r.steps) h

/-- Independent declared bounds on the complete recorded chronological list,
including the initial vertex; zero records and zero bounds need no exception. -/
def boundsCheck (g : Data) (r : Record) (K V E : ℕ) : Bool :=
  decide (r.steps.length≤K) && (PathChecker.vertices g r).all (fun v =>
    decide ((GraphAcceptance.nodes v).length≤V ∧ v.weighted_edges.length≤E))

def boundedCheck (g h : Data) (r : Record) (K V E : ℕ) : Bool :=
  check g h r && boundsCheck g r K V E

theorem boundsCheck_iff (g : Data) (r : Record) (K V E : ℕ) : boundsCheck g r K V E=true ↔
    r.steps.length≤K ∧ ∀ v∈PathChecker.vertices g r,
      (GraphAcceptance.nodes v).length≤V ∧ v.weighted_edges.length≤E := by
  simp [boundsCheck,Bool.and_eq_true,List.all_eq_true]

noncomputable section

/-- Keep the actual data move outside proof elimination. All its scientific
proof fields are earned from the SAME ordinary admission-check witness. -/
def admittedPrimitive {a out : Data} (m : F.Move) (ha : F.admitB a m out=true) : F.Primitive a out :=
  { move := m
    choice := ((FreshEquivariantGenerators.admitB_iff a out m).mp ha).1
    executed := ((FreshEquivariantGenerators.admitB_iff a out m).mp ha).2.1
    accepted := by
      change ((FreshEquivariantGenerators.choiceB a m && (F.execute? a m == some out)) &&
        FreshEquivariantGenerators.semanticGuardB a out)=true at ha
      exact (Bool.and_eq_true_iff.mp ha).2 }

/-- Actual recorded move parameters, actual computed output, actual admission
and output isomorphism, as a CONCLUSION rather than input record fields. -/
def Executed (a : Data) (m : F.Move) (b : Data) : Prop :=
  ∃ (out : Data) (p : F.Primitive a out),p.move=m ∧ F.execute? a m=some out ∧
    F.admitB a m out=true ∧ Nonempty (WeightedIso out b)

def ExecutedStep (g : Data) (s : Step) : Prop :=
  if s.reverse then Executed s.target s.move g else Executed g s.move s.target

def Trace (g : Data) (ss : List Step) : Prop :=
  (ss.foldr (fun s tail current => ExecutedStep current s ∧ tail s.target) (fun _ : Data => True)) g

theorem oriented_sound {a b : Data} {m : F.Move} (hc : orientedCheck a m b=true) :
    Executed a m b ∧ Nonempty (F.Span a b) := by
  cases he : F.execute? a m with
  | none => simp only [orientedCheck,he,Bool.false_eq_true] at hc
  | some out =>
    have hh : F.admitB a m out=true ∧ weightedIsoB out b=true := by
      simpa only [orientedCheck,he,Bool.and_eq_true] using hc
    let p := admittedPrimitive m hh.1
    have hi := (weightedIsoB_iff out b).mp hh.2
    refine ⟨⟨out,p,rfl,he,hh.1,hi⟩,?_⟩
    exact (FreshEquivariantGenerators.span_primitive_dictionary a b p.structural.1).mpr ⟨out,⟨p⟩,hi⟩

theorem step_sound {g : Data} {s : Step} (hc : stepCheck g s=true) :
    Nonempty (F.Span g s.target ⊕ F.Span s.target g) ∧ ExecutedStep g s ∧
      LegalSymmetricWords.legalB s.target=true := by
  have hh : LegalSymmetricWords.legalB s.target=true ∧
      (if s.reverse then orientedCheck s.target s.move g else orientedCheck g s.move s.target)=true := by
    simpa only [stepCheck,Bool.and_eq_true] using hc
  cases hr : s.reverse
  · have ho : orientedCheck g s.move s.target=true := by simpa only [hr,Bool.false_eq_true,if_false] using hh.2
    obtain ⟨hex,⟨f⟩⟩ := oriented_sound ho
    exact ⟨⟨.inl f⟩,by simpa only [ExecutedStep,hr,Bool.false_eq_true,if_false] using hex,hh.1⟩
  · have ho : orientedCheck s.target s.move g=true := by simpa only [hr,if_true] using hh.2
    obtain ⟨hex,⟨f⟩⟩ := oriented_sound ho
    exact ⟨⟨.inr f⟩,by simpa only [ExecutedStep,hr,if_true] using hex,hh.1⟩

/-- Constructed path to the ACTUAL chronological endpoint. Its record move
trace is separately earned because Span itself intentionally forgets which
concrete source representative/move realized it. -/
theorem walk_sound (ss : List Step) (g : Data) (hg : LegalSymmetricWords.legalB g=true)
    (hc : walkCheck g ss=true) :
    ∃ p : S.SpanPath g (PathChecker.endpoint g ss),p.length=ss.length ∧
      p.vertices=g::ss.map PathChecker.Step.target ∧
      (∀ v∈p.vertices,LegalSymmetricWords.legalB v=true) ∧ Trace g ss := by
  induction ss generalizing g with
  | nil => exact ⟨.nil,rfl,rfl,by simpa using hg,trivial⟩
  | cons s ss ih =>
    have hc' : stepCheck g s=true ∧ walkCheck s.target ss=true := by
      simpa only [walkCheck_cons,Bool.and_eq_true] using hc
    obtain ⟨⟨edge⟩,he,ht⟩ := step_sound hc'.1
    obtain ⟨q,hl,hv,hlegal,htrace⟩ := ih s.target ht hc'.2
    let a : S.SpanPath g s.target := Quiver.Path.cons Quiver.Path.nil edge
    refine ⟨a.comp q,?_,?_,?_,?_⟩
    · simp only [Quiver.Path.length_comp,hl,List.length_cons]
      change 1+ss.length=ss.length+1
      omega
    · rw [Quiver.Path.vertices_comp,hv]
      rfl
    · intro v hm
      rw [Quiver.Path.vertices_comp] at hm
      change v∈[g]++q.vertices at hm
      rcases List.mem_append.mp hm with hm | hm
      · have hv : v=g := by simpa only [List.mem_singleton] using hm
        simpa only [hv] using hg
      · exact hlegal v hm
    · exact ⟨he,htrace⟩

/-- Full physical CONNECT evidence for an ordinary rational record. The final
WeightedIso is earned by the computed physical comparison, never assumed. -/
def ConnectedBy (g h : Data) (r : Record) : Prop :=
  ∃ p : S.SpanPath g (PathChecker.endpoint g r.steps),
    Nonempty (WeightedIso (PathChecker.endpoint g r.steps) h) ∧ p.length=r.steps.length ∧
    p.vertices=PathChecker.vertices g r ∧ LegalSymmetricWords.legalB g=true ∧
    LegalSymmetricWords.legalB h=true ∧
    (∀ v∈p.vertices,LegalSymmetricWords.legalB v=true) ∧ Trace g r.steps

theorem checked_path {g h : Data} {r : Record} (hc : check g h r=true) : ConnectedBy g h r := by
  have hh : ((LegalSymmetricWords.legalB g=true ∧ LegalSymmetricWords.legalB h=true) ∧
      walkCheck g r.steps=true) ∧ weightedIsoB (PathChecker.endpoint g r.steps) h=true := by
    simpa only [check,Bool.and_eq_true] using hc
  obtain ⟨p,hl,hv,hlegal,htrace⟩ := walk_sound r.steps g hh.1.1.1 hh.1.2
  exact ⟨p,(weightedIsoB_iff _ _).mp hh.2,hl,hv,hh.1.1.1,hh.1.1.2,hlegal,htrace⟩

def WithinBounds {g k : Data} (p : S.SpanPath g k) (K V E : ℕ) : Prop :=
  p.length≤K ∧ ∀ v∈p.vertices,(GraphAcceptance.nodes v).length≤V ∧ v.weighted_edges.length≤E

def BoundedConnectedBy (g h : Data) (r : Record) (K V E : ℕ) : Prop :=
  ∃ p : S.SpanPath g (PathChecker.endpoint g r.steps),
    Nonempty (WeightedIso (PathChecker.endpoint g r.steps) h) ∧ p.length=r.steps.length ∧
    p.vertices=PathChecker.vertices g r ∧ WithinBounds p K V E ∧
    LegalSymmetricWords.legalB g=true ∧ LegalSymmetricWords.legalB h=true ∧
    (∀ v∈p.vertices,LegalSymmetricWords.legalB v=true) ∧ Trace g r.steps

theorem bounded_checked_path {g h : Data} {r : Record} {K V E : ℕ}
    (hc : boundedCheck g h r K V E=true) : BoundedConnectedBy g h r K V E := by
  have hh : check g h r=true ∧ boundsCheck g r K V E=true := by
    simpa only [boundedCheck,Bool.and_eq_true] using hc
  obtain ⟨p,hi,hl,hv,hg,hh',hlegal,htrace⟩ := checked_path hh.1
  have hb := (boundsCheck_iff g r K V E).mp hh.2
  exact ⟨p,hi,hl,hv,⟨by simpa only [hl] using hb.1,by simpa only [hv] using hb.2⟩,
    hg,hh',hlegal,htrace⟩

/-- The requested representative h inherits the same size caps through its
EARNED final isomorphism; neither cap is inferred from depth. -/
theorem bounded_requested_caps {g h : Data} {r : Record} {K V E : ℕ}
    (hc : boundedCheck g h r K V E=true) :
    (GraphAcceptance.nodes h).length≤V ∧ h.weighted_edges.length≤E := by
  obtain ⟨p,⟨i⟩,_,_,hb,_,_,_,_⟩ := bounded_checked_path hc
  exact SpanWordCoverage.iso_caps i V E (hb.2 _ p.end_mem_vertices)

theorem nil_check_iff (g h : Data) : check g h ⟨[]⟩=true ↔
    LegalSymmetricWords.legalB g=true ∧ LegalSymmetricWords.legalB h=true ∧ Nonempty (WeightedIso g h) := by
  simp only [check,walkCheck_nil,PathChecker.endpoint_nil,Bool.and_eq_true,Bool.and_true,weightedIsoB_iff]
  exact and_assoc

end

namespace Controls
open LegalSymmetricWords GraphAcceptance

theorem weightedIso_refl (g : Data) : weightedIsoB g g=true :=
  (weightedIsoB_iff g g).mpr ⟨WeightedIso.refl g⟩

noncomputable def metadataIso (g : Data) (name family : String) :
    WeightedIso g (withMetadata g name family) :=
  permutationIso g (withMetadata g name family) rfl (List.Perm.refl _) (List.Perm.refl _)

theorem metadata_legal (g : Data) (hg : LegalSymmetricWords.legalB g=true) (name family : String) :
    LegalSymmetricWords.legalB (withMetadata g name family)=true := by
  let i := metadataIso g name family
  have vg := LegalSymmetricWords.legal_valid g hg
  have vh := FreshEquivariantGenerators.valid_transport i vg vg.2.2.1
  apply (LegalSymmetricWords.legalB_iff _).mpr
  exact ⟨(GraphAcceptance.structuralB_iff _).mpr vh,
    i.uniqueB_iff.mp (LegalSymmetricWords.legal_analysis_unique g hg)⟩

theorem series_oriented : orientedCheck tinySeriesSource (.series "m") tinySeriesTarget=true := by
  have he : F.execute? tinySeriesSource (.series "m")=some tinySeriesTarget := TinySeriesProof.executed
  change (match F.execute? tinySeriesSource (.series "m") with
    | none => false
    | some out => F.admitB tinySeriesSource (.series "m") out && weightedIsoB out tinySeriesTarget)=true
  rw [he]
  exact Bool.and_eq_true_iff.mpr ⟨PathChecker.Controls.series_admitted,weightedIso_refl _⟩

theorem forward_accepted : check tinySeriesSource tinySeriesTarget PathChecker.Controls.forward=true := by
  simp only [check,PathChecker.Controls.forward,walkCheck_cons,walkCheck_nil,stepCheck,
    PathChecker.endpoint_cons,PathChecker.endpoint_nil,PathChecker.Controls.source_legal,
    PathChecker.Controls.target_legal,series_oriented,weightedIso_refl,
    Bool.false_eq_true,if_false,Bool.true_and,Bool.and_true]

theorem reverse_accepted : check tinySeriesTarget tinySeriesSource PathChecker.Controls.reverse=true := by
  simp only [check,PathChecker.Controls.reverse,walkCheck_cons,walkCheck_nil,stepCheck,
    PathChecker.endpoint_cons,PathChecker.endpoint_nil,PathChecker.Controls.source_legal,
    PathChecker.Controls.target_legal,series_oriented,weightedIso_refl,
    if_true,Bool.true_and,Bool.and_true]

/-- A physical zero-step CONNECT despite changed name AND family metadata. -/
def copiedTarget : Data := {tinySeriesTarget with name := "physical-zero-copy",family := "other-family"}

theorem zero_metadata_accepted : check tinySeriesTarget copiedTarget ⟨[]⟩=true := by
  apply (nil_check_iff _ _).mpr
  exact ⟨PathChecker.Controls.target_legal,
    metadata_legal tinySeriesTarget PathChecker.Controls.target_legal "physical-zero-copy" "other-family",
    ⟨metadataIso tinySeriesTarget "physical-zero-copy" "other-family"⟩⟩

theorem zero_metadata_bounded_accepted : boundedCheck tinySeriesTarget copiedTarget ⟨[]⟩ 0 2 1=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨zero_metadata_accepted,?_⟩
  apply (boundsCheck_iff _ _ _ _ _).mpr
  refine ⟨by decide +kernel,?_⟩
  intro v hv
  have hv : v=tinySeriesTarget := by
    change v∈[tinySeriesTarget] at hv
    exact List.mem_singleton.mp hv
  subst v
  rw [TinySeriesProof.target_nodes]
  decide +kernel

theorem metadata_literal_different : tinySeriesTarget≠copiedTarget := by decide +kernel

/-- Positive but different physical capacity: no isomorphism can repair it. -/
def badWeight : Data := {tinySeriesTarget with weighted_edges := [⟨"L","R",2⟩]}
def badLabels : Data := {tinySeriesTarget with boundaries := ["A","R"],boundary_nodes := [("A","L"),("R","R")]}

theorem badWeight_legal : LegalSymmetricWords.legalB badWeight=true := by
  apply (LegalSymmetricWords.legalB_iff _).mpr
  constructor
  · apply (structuralB_iff _).mpr
    refine ⟨TinySeriesProof.target_terminal,?_,?_,?_,List.cons_ne_nil _ _⟩
    · intro r hr
      change r∈[⟨"L","R",2⟩] at hr
      have he := List.mem_singleton.mp hr
      subst r
      norm_num
    · intro r hr
      change r∈[⟨"L","R",2⟩] at hr
      have he := List.mem_singleton.mp hr
      subst r
      exact TinySeriesProof.L_lt_R
    · change ([("L","R")] : List (String×String)).Nodup
      decide +kernel
  · apply List.all_eq_true.mpr
    intro r hr
    change r∈(regions badWeight).map (analyzeRegion badWeight) at hr
    obtain ⟨R,_,rfl⟩ := List.mem_map.mp hr
    have hs : freeSubsets badWeight=[[]] := by
      change (freeNodes badWeight).sublists=[[]]
      rw [show freeNodes badWeight=[] from TinySeriesProof.target_free]
      rfl
    have hc : costs badWeight R=[qcost badWeight R []] := by
      change (freeSubsets badWeight).map (qcost badWeight R)=_
      rw [hs]
      rfl
    have hm : qminimum badWeight R=qcost badWeight R [] := by
      dsimp only [qminimum]
      simp only [hc]
      rfl
    change ((active badWeight R).length==1)=true
    dsimp only [active]
    rw [hs,hm]
    simp only [beq_self_eq_true,List.filter_cons,List.filter_nil,if_true]
    rfl
theorem badLabels_legal : LegalSymmetricWords.legalB badLabels=true := by
  apply (LegalSymmetricWords.legalB_iff _).mpr
  constructor
  · apply (structuralB_iff _).mpr
    refine ⟨(by
      apply (terminal_valid_iff _).mpr
      change (["A","R"] : List String).Nodup ∧ ["A","R"].Nodup ∧
        (["A","R"] : List String).toFinset=["A","R"].toFinset ∧ ["L","R"].Nodup
      exact ⟨by decide +kernel,by decide +kernel,rfl,by decide +kernel⟩),?_,?_,?_,List.cons_ne_nil _ _⟩
    · intro r hr
      change r∈[⟨"L","R",1⟩] at hr
      have he := List.mem_singleton.mp hr
      subst r
      norm_num
    · intro r hr
      change r∈[⟨"L","R",1⟩] at hr
      have he := List.mem_singleton.mp hr
      subst r
      exact TinySeriesProof.L_lt_R
    · change ([("L","R")] : List (String×String)).Nodup
      decide +kernel
  · apply List.all_eq_true.mpr
    intro r hr
    change r∈(regions badLabels).map (analyzeRegion badLabels) at hr
    obtain ⟨R,_,rfl⟩ := List.mem_map.mp hr
    have hs : freeSubsets badLabels=[[]] := by
      change (freeNodes badLabels).sublists=[[]]
      rw [show freeNodes badLabels=[] from TinySeriesProof.target_free]
      rfl
    have hc : costs badLabels R=[qcost badLabels R []] := by
      change (freeSubsets badLabels).map (qcost badLabels R)=_
      rw [hs]
      rfl
    have hm : qminimum badLabels R=qcost badLabels R [] := by
      dsimp only [qminimum]
      simp only [hc]
      rfl
    change ((active badLabels R).length==1)=true
    dsimp only [active]
    rw [hs,hm]
    simp only [beq_self_eq_true,List.filter_cons,List.filter_nil,if_true]
    rfl
theorem weight_iso_rejected : weightedIsoB tinySeriesTarget badWeight=false := by
  cases hc : weightedIsoB tinySeriesTarget badWeight with
  | false => rfl
  | true =>
    obtain ⟨i⟩ := (weightedIsoB_iff _ _).mp hc
    have hw := i.edge_rows.map Row.weight
    change ([1] : List ℚ).Perm [2] at hw
    have hn := hw.subset (List.mem_singleton_self (1:ℚ))
    norm_num at hn
theorem label_iso_rejected : weightedIsoB tinySeriesTarget badLabels=false := by
  cases hc : weightedIsoB tinySeriesTarget badLabels with
  | false => rfl
  | true =>
    obtain ⟨i⟩ := (weightedIsoB_iff _ _).mp hc
    have hn : tinySeriesTarget.boundaries≠badLabels.boundaries := by decide +kernel
    exact False.elim (hn i.ordered_labels)
theorem truncated_iso_rejected : weightedIsoB tinySeriesSource tinySeriesTarget=false := by
  cases hc : weightedIsoB tinySeriesSource tinySeriesTarget with
  | false => rfl
  | true =>
    obtain ⟨i⟩ := (weightedIsoB_iff _ _).mp hc
    have hn := i.edge_rows.length_eq
    change 2=1 at hn
    omega

theorem weight_mutation_rejected : check tinySeriesSource badWeight PathChecker.Controls.forward=false := by
  change (_ && weightedIsoB tinySeriesTarget badWeight)=false
  rw [weight_iso_rejected]
  exact Bool.and_false _

theorem label_mutation_rejected : check tinySeriesSource badLabels PathChecker.Controls.forward=false := by
  change (_ && weightedIsoB tinySeriesTarget badLabels)=false
  rw [label_iso_rejected]
  exact Bool.and_false _

theorem truncation_rejected : check tinySeriesSource tinySeriesTarget ⟨[]⟩=false := by
  change (_ && weightedIsoB tinySeriesSource tinySeriesTarget)=false
  rw [truncated_iso_rejected]
  exact Bool.and_false _

theorem forward_bounds : boundsCheck tinySeriesSource PathChecker.Controls.forward 1 3 2=true := by
  apply (boundsCheck_iff _ _ _ _ _).mpr
  refine ⟨by decide +kernel,?_⟩
  intro v hv
  change v∈[tinySeriesSource,tinySeriesTarget] at hv
  rcases List.mem_cons.mp hv with hv | hv
  · subst v
    rw [TinySeriesProof.source_nodes]
    decide +kernel
  · have hv := List.mem_singleton.mp hv
    subst v
    rw [TinySeriesProof.target_nodes]
    decide +kernel

theorem forward_bounded_accepted : boundedCheck tinySeriesSource tinySeriesTarget PathChecker.Controls.forward 1 3 2=true :=
  Bool.and_eq_true_iff.mpr ⟨forward_accepted,forward_bounds⟩

theorem depth_mutation_rejected : boundsCheck tinySeriesSource PathChecker.Controls.forward 0 3 2=false := by decide +kernel

end Controls
end SixBirdsQGGR.Moves.PhysicalPathChecker
