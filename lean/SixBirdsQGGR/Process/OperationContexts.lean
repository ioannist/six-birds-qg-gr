import SixBirdsQGGR.Process.OperationLocality

/-! F45 on actual ordered-circuit laboratory contexts, with full shared-input
outputs. The surrounding process context is fixed, never inferred from the
local operation quotient. Public outcomes and local program histories remain. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalOperation
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality
variable {α β γ A B : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype A] [Fintype B]

abbrev LabHistories (α β : Type) := History (α×Qubit) Qubit × History (β×Qubit) Qubit

def labSignature (h : LabHistories α β) := (h.1.signature,h.2.signature)

theorem lab_signature_surjective : Function.Surjective (labSignature (α:=α) (β:=β)) := by
  intro M
  refine ⟨(realize M.1,realize M.2),?_⟩
  simp only [labSignature,realize_signature]

def contextChannel (b : Comb.Branch) (h : LabHistories α β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) : CMatrix (γ×Final) (γ×Final) :=
  Comb.branchOutput b h.1.operator h.2.operator σ

theorem context_return (b : Comb.Branch) (h : LabHistories α β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    contextChannel b h σ=Comb.testerOutput b.matrix h.1.signature.val h.2.signature.val σ :=
  Comb.branch_output_return b h.1.operator h.2.operator σ

theorem context_locality (b : Comb.Branch) :
    LocalToDomain (labSignature (α:=α) (β:=β)) (contextChannel (γ:=γ) b) := by
  refine ⟨fun M σ => Comb.testerOutput b.matrix M.1.val M.2.val σ,?_⟩
  funext h σ
  exact (context_return b h σ).symm

theorem context_no_obstruction (b : Comb.Branch) :
    LocalityObstructionEmpty (labSignature (α:=α) (β:=β)) (contextChannel (γ:=γ) b) :=
  (locality_iff_no_obstruction _ _ lab_signature_surjective).mp (context_locality b)

def labWords (ga gb : List (History Qubit Qubit)) (h : LabHistories α β) : LabHistories α β :=
  (postWord ga h.1,postWord gb h.2)

theorem context_word_locality (b : Comb.Branch) (ga gb : List (History Qubit Qubit)) :
    DynamicLocality (labSignature (α:=α) (β:=β)) (labWords ga gb) (contextChannel (γ:=γ) b) := by
  refine ⟨fun M σ => Comb.testerOutput b.matrix (signatureWord ga M.1).val
    (signatureWord gb M.2).val σ,?_⟩
  funext h σ
  simp only [Function.comp_apply,context_return,labWords,word_square,labSignature]

def reportedLabSignature (h : Reported (α×Qubit) Qubit A × Reported (β×Qubit) Qubit B) :=
  (reportSignature h.1,reportSignature h.2)

theorem reported_lab_signature_surjective :
    Function.Surjective (reportedLabSignature (α:=α) (β:=β) (A:=A) (B:=B)) := by
  intro M
  refine ⟨(realizeReports M.1,realizeReports M.2),?_⟩
  simp only [reportedLabSignature,realize_reports_signature]

def reportedContext (b : Comb.Branch)
    (h : Reported (α×Qubit) Qubit A × Reported (β×Qubit) Qubit B)
    (a : A) (c : B) := contextChannel (γ:=γ) b (h.1 a,h.2 c)

theorem reported_context_locality (b : Comb.Branch) :
    LocalToDomain (reportedLabSignature (α:=α) (β:=β) (A:=A) (B:=B)) (reportedContext (γ:=γ) b) := by
  refine ⟨fun M a c σ => Comb.testerOutput b.matrix (M.1 a).val (M.2 c).val σ,?_⟩
  funext h a c σ
  exact (context_return b (h.1 a,h.2 c) σ).symm

theorem reported_context_no_obstruction (b : Comb.Branch) :
    LocalityObstructionEmpty (reportedLabSignature (α:=α) (β:=β) (A:=A) (B:=B))
      (reportedContext (γ:=γ) b) :=
  (locality_iff_no_obstruction _ _ reported_lab_signature_surjective).mp (reported_context_locality b)

theorem complete_reports_tp (h : CompleteReports (I:=α×Qubit) (O:=Qubit) (A:=A)) :
    AncTP (∑ a, (h.val a).signature.val) := by
  intro i j
  have ht := (reports_complete_iff h.val).mp h.property i j
  by_cases he : i=j <;> simpa [reportsTP,reportSignature,he] using ht

theorem reported_context_probability_law {F : Type} [Fintype F] (b : Comb.Branch)
    (h : CompleteReports (I:=α×Qubit) (O:=Qubit) (A:=A))
    (k : CompleteReports (I:=β×Qubit) (O:=Qubit) (A:=B))
    (σ : Density ((α×β)×γ)) (E : F → CMatrix (γ×Final) (γ×Final))
    (hpE : ∀ f, (E f).PosSemidef) (hE : ∑ f, E f=1) :
    (∑ a, ∑ c, ∑ f, Matrix.trace (E f*reportedContext b (h.val,k.val) a c σ.matrix))=1 ∧
      ∀ a c f, 0≤Matrix.trace (E f*reportedContext b (h.val,k.val) a c σ.matrix) ∧
        Matrix.trace (E f*reportedContext b (h.val,k.val) a c σ.matrix)≤1 := by
  simp only [reportedContext,context_return]
  simp_rw [Comb.tester_output_pairing]
  exact Comb.branch_probability_valid b _ _ _ _ _ _ σ
    (fun a => (h.val a).signature.val) (fun c => (k.val c).signature.val) E
    (fun a => (h.val a).signature.property) (fun c => (k.val c).signature.property)
    hpE (complete_reports_tp h) (complete_reports_tp k) hE

open Operational.LocalMemory in
theorem program_context_return {R E D U V : Type} [Fintype R] [Fintype E] [Fintype D]
    [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
    (C : Comb.Circuit R E D U V) {X Y : Alphabet} {i : Fin X.states} {j : Fin Y.states}
    (T : Program X i) (S : Program Y j) (l : Leaves T) (m : Leaves S)
    (σ : CMatrix ((X.memory i×Y.memory j)×γ) ((X.memory i×Y.memory j)×γ)) :
    contextChannel (Comb.branchAB C) (programReports T l,programReports S m) σ=
      Comb.programOutput C T S l m σ := by
  rw [context_return,program_reports_return,program_reports_return,Comb.branchAB_return,
    Comb.program_output_return]

end SixBirdsQGGR.Process.LocalOperation
