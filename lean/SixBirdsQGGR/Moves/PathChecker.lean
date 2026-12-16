import SixBirdsQGGR.Moves.LegalPathWordPresentation

/-! P4517 SOURCE ONLY / UNQUALIFIED. Root owns compilation and acceptance.
Computable rational graph/move records earn actual FreshPath letters. Reverse
means admission of the stored move FROM the successive target TO the current
source. No historical-name carrier, Path field or CONNECT law is an input. -/
namespace SixBirdsQGGR.Moves.PathChecker
open SixBirdsQGGR SourceGraphDecoding
namespace F
export FreshEquivariantGenerators (Move Primitive admitB)
end F
namespace P
export LegalPathWordPresentation (FreshPath)
end P
attribute [local instance 2000] LegalPathWordPresentation.freshQuiver

structure Step where
  reverse : Bool
  move : F.Move
  target : Data
  deriving DecidableEq, Repr

structure Record where
  steps : List Step
  deriving DecidableEq, Repr

def stepCheck (g : Data) (s : Step) : Bool :=
  if s.reverse then F.admitB s.target s.move g else F.admitB g s.move s.target

/-- Existing library folds keep the executable checker free of new handwritten
recursive runtime functions. The four equations below expose the intended walk. -/
def endpoint (g : Data) (ss : List Step) : Data :=
  (ss.foldr (fun s tail (_ : Data) => tail s.target) (fun current => current)) g

def walkCheck (g : Data) (ss : List Step) : Bool :=
  (ss.foldr (fun s tail current => stepCheck current s && tail s.target) (fun _ : Data => true)) g

theorem endpoint_nil (g : Data) : endpoint g []=g := rfl
theorem endpoint_cons (g : Data) (s : Step) (ss : List Step) :
    endpoint g (s::ss)=endpoint s.target ss := rfl
theorem walkCheck_nil (g : Data) : walkCheck g []=true := rfl
theorem walkCheck_cons (g : Data) (s : Step) (ss : List Step) :
    walkCheck g (s::ss)=(stepCheck g s && walkCheck s.target ss) := rfl

/-- Chronological vertices include BOTH endpoints even for an empty record. -/
def vertices (g : Data) (r : Record) : List Data := g::r.steps.map Step.target

def letters (r : Record) : List (Bool × F.Move) := r.steps.map (fun s => (s.reverse,s.move))

def check (g h : Data) (r : Record) : Bool :=
  LegalSymmetricWords.legalB g && walkCheck g r.steps && decide (endpoint g r.steps=h)

theorem nil_check_iff (g h : Data) : check g h ⟨[]⟩=true ↔
    LegalSymmetricWords.legalB g=true ∧ g=h := by
  simp [check,walkCheck,endpoint]

noncomputable section

/-- Exact move events, retaining fresh merged/center names rather than erasing
those parameters to the historical six-family shape. -/
def actualLetters : {g h : Data} → P.FreshPath g h → List (Bool × F.Move) := by
  intro g h p
  induction p with
  | nil => exact []
  | @cons b c p e ih => exact ih ++ [Sum.elim (fun a : F.Primitive b c => (false,a.move))
      (fun a : F.Primitive c b => (true,a.move)) e]

theorem actualLetters_comp {g h k : Data} (p : P.FreshPath g h) (q : P.FreshPath h k) :
    actualLetters (p.comp q)=actualLetters p ++ actualLetters q := by
  induction q with
  | nil => simp [actualLetters]
  | @cons b c q e ih =>
    rw [Quiver.Path.comp_cons]
    let event : Bool × F.Move := Sum.elim
      (fun a : F.Primitive b c => (false,a.move))
      (fun a : F.Primitive c b => (true,a.move)) e
    change actualLetters (p.comp q) ++ [event] = actualLetters p ++ (actualLetters q ++ [event])
    rw [ih,List.append_assoc]

/-- Derive all proof fields from the same actual admission check while keeping
the data move outside proof elimination, so its trace projection is literal. -/
def checkedPrimitive {g h : Data} (m : F.Move) (ha : F.admitB g m h=true) : F.Primitive g h :=
  { move := m
    choice := ((FreshEquivariantGenerators.admitB_iff g h m).mp ha).1
    executed := ((FreshEquivariantGenerators.admitB_iff g h m).mp ha).2.1
    accepted := by
      have hp := (FreshEquivariantGenerators.admitB_iff g h m).mp ha
      dsimp only [FreshEquivariantGenerators.semanticGuardB]
      rw [Bool.and_eq_true,Bool.and_eq_true,GraphAcceptance.structuralB_iff,GraphAcceptance.structuralB_iff]
      exact ⟨⟨hp.2.2.1,hp.2.2.2.1⟩,hp.2.2.2.2⟩ }

def checkedEdge (g : Data) (s : Step) (hs : stepCheck g s=true) :
    F.Primitive g s.target ⊕ F.Primitive s.target g :=
  match hr : s.reverse with
  | false => .inl (checkedPrimitive s.move (by
      simpa only [stepCheck,hr,Bool.false_eq_true,if_false] using hs))
  | true => .inr (checkedPrimitive s.move (by
      simpa only [stepCheck,hr,if_true] using hs))

theorem checkedEdge_legal (g : Data) (s : Step) (hs : stepCheck g s=true) :
    LegalSymmetricWords.legalB g=true ∧ LegalSymmetricWords.legalB s.target=true := by
  cases he : checkedEdge g s hs with
  | inl a => exact LegalPathWordPresentation.primitive_legal a
  | inr a => exact (LegalPathWordPresentation.primitive_legal a).symm

theorem checkedPrimitive_move {g h : Data} (m : F.Move) (ha : F.admitB g m h=true) :
    (checkedPrimitive m ha).move=m := rfl

theorem checkedEdge_letters (g : Data) (s : Step) (hs : stepCheck g s=true) :
    actualLetters (Quiver.Path.cons Quiver.Path.nil (checkedEdge g s hs))=[(s.reverse,s.move)] := by
  change actualLetters (Quiver.Path.nil.cons (checkedEdge g s hs))=[(s.reverse,s.move)]
  rcases s with ⟨rev,move,target⟩
  cases rev <;> simp [checkedEdge,actualLetters,checkedPrimitive_move]

/-- Acceptance constructs a genuine path, its exact chronological vertices and
actual letters, length and legality. The source legality is needed for nil. -/
theorem walk_sound (ss : List Step) (g : Data)
    (hg : LegalSymmetricWords.legalB g=true) (hs : walkCheck g ss=true) :
    ∃ p : P.FreshPath g (endpoint g ss),
      p.length=ss.length ∧ p.vertices=g::ss.map Step.target ∧
      actualLetters p=ss.map (fun s => (s.reverse,s.move)) ∧
      ∀ v∈p.vertices,LegalSymmetricWords.legalB v=true := by
  induction ss generalizing g with
  | nil => exact ⟨.nil,rfl,rfl,rfl,by simpa using hg⟩
  | cons s ss ih =>
    have hh : stepCheck g s=true ∧ walkCheck s.target ss=true := by
      simpa only [walkCheck_cons,Bool.and_eq_true] using hs
    obtain ⟨q,hl,hv,he,hlegal⟩ := ih s.target (checkedEdge_legal g s hh.1).2 hh.2
    let a : P.FreshPath g s.target := Quiver.Path.cons Quiver.Path.nil (checkedEdge g s hh.1)
    refine ⟨a.comp q,?_,?_,?_,?_⟩
    · simp only [Quiver.Path.length_comp,hl,List.length_cons]
      change 1+ss.length=ss.length+1
      omega
    · rw [Quiver.Path.vertices_comp,hv]
      rfl
    · rw [actualLetters_comp,checkedEdge_letters,he]
      rfl
    · intro v hm
      rw [Quiver.Path.vertices_comp] at hm
      change v∈[g]++q.vertices at hm
      rcases List.mem_append.mp hm with hm | hm
      · have hv : v=g := by simpa only [List.mem_singleton] using hm
        simpa only [hv] using hg
      · exact hlegal v hm

theorem checked_path {g h : Data} {r : Record} (hc : check g h r=true) :
    ∃ p : P.FreshPath g h,
      p.length=r.steps.length ∧ p.vertices=vertices g r ∧ actualLetters p=letters r ∧
      LegalSymmetricWords.legalB g=true ∧ LegalSymmetricWords.legalB h=true ∧
      ∀ v∈p.vertices,LegalSymmetricWords.legalB v=true := by
  have hh : (LegalSymmetricWords.legalB g=true ∧ walkCheck g r.steps=true) ∧ endpoint g r.steps=h := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using hc
  obtain ⟨p,hl,hv,he,hlegal⟩ := walk_sound r.steps g hh.1.1 hh.1.2
  cases hh.2
  exact ⟨p,hl,hv,he,hh.1.1,hlegal _ p.end_mem_vertices,hlegal⟩

end

/-! Tiny accepted distinct-capacity SERIES facts are already imported through
LegalPathWordPresentation. These controls use the actual fresh dispatcher. -/
namespace Controls
open LegalSymmetricWords

theorem series_admitted : F.admitB tinySeriesSource (.series "m") tinySeriesTarget=true := by
  obtain ⟨vg,vh,hc,he,hg⟩ := (GraphAcceptance.admitB_iff _ _ _ _).mp tinySeries_admitted
  exact (FreshEquivariantGenerators.admitB_iff _ _ _).mpr ⟨hc,he,vg,vh,hg⟩

def forward : Record := ⟨[⟨false,.series "m",tinySeriesTarget⟩]⟩
def reverse : Record := ⟨[⟨true,.series "m",tinySeriesSource⟩]⟩

theorem source_legal : LegalSymmetricWords.legalB tinySeriesSource=true :=
  (LegalPathWordPresentation.primitive_legal
    (FreshEquivariantGenerators.Primitive.ofAdmission (.series "m") series_admitted)).1

theorem target_legal : LegalSymmetricWords.legalB tinySeriesTarget=true :=
  (LegalPathWordPresentation.primitive_legal
    (FreshEquivariantGenerators.Primitive.ofAdmission (.series "m") series_admitted)).2

theorem forward_accepted : check tinySeriesSource tinySeriesTarget forward=true := by
  simp only [check,forward,walkCheck_cons,walkCheck_nil,stepCheck,endpoint_cons,endpoint_nil,series_admitted,source_legal,
    Bool.false_eq_true,if_false,eq_self_iff_true,decide_true,Bool.and_self,Bool.and_true]

theorem reverse_accepted : check tinySeriesTarget tinySeriesSource reverse=true := by
  simp only [check,reverse,walkCheck_cons,walkCheck_nil,stepCheck,endpoint_cons,endpoint_nil,series_admitted,target_legal,
    if_true,eq_self_iff_true,decide_true,Bool.and_self,Bool.and_true]

theorem truncated_rejected : check tinySeriesSource tinySeriesTarget ⟨[]⟩=false := by
  simp [check,walkCheck,endpoint,tinySeries_distinct]

theorem endpoint_mismatch_rejected : check tinySeriesSource tinySeriesSource forward=false := by
  simp [check,forward,endpoint,Ne.symm tinySeries_distinct]

/-- A valid SERIES move with its successive target graph changed back to source
fails the actual exact-execution equality, independently of semantic guarding. -/
theorem target_mutation_rejected :
    check tinySeriesSource tinySeriesSource ⟨[⟨false,.series "m",tinySeriesSource⟩]⟩=false := by
  have hm : (FreshEquivariantGenerators.execute? tinySeriesSource (.series "m") == some tinySeriesSource)=false := by
    rw [show FreshEquivariantGenerators.execute? tinySeriesSource (.series "m")=some tinySeriesTarget from
      TinySeriesProof.executed]
    decide +kernel
  have hs : stepCheck tinySeriesSource ⟨false,.series "m",tinySeriesSource⟩=false := by
    change (FreshEquivariantGenerators.choiceB tinySeriesSource (.series "m") &&
      (FreshEquivariantGenerators.execute? tinySeriesSource (.series "m") == some tinySeriesSource) &&
      FreshEquivariantGenerators.semanticGuardB tinySeriesSource tinySeriesSource)=false
    rw [hm]
    simp only [Bool.and_false,Bool.false_and]
  change (LegalSymmetricWords.legalB tinySeriesSource &&
    (stepCheck tinySeriesSource ⟨false,.series "m",tinySeriesSource⟩ && true) &&
    decide (tinySeriesSource=tinySeriesSource))=false
  rw [hs]
  simp only [Bool.false_and,Bool.and_false]

end Controls
end SixBirdsQGGR.Moves.PathChecker
