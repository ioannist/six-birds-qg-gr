import SixBirdsQGGR.Process.InstrumentTreeControls
import SixBirdsQGGR.Process.HeisenbergClosure

/-! Outcome-resolved future observations on raw Hermitian process matrices.
Letters are actual public reports of complete instruments. A selected letter
need not preserve trace; complete tree totals retain process validity separately. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.InstrumentBranchObservability
open FinalOperations InstrumentTrees ContinuationHS QuantumObservability

structure Letter where
  instrument : Instrument
  report : Fin instrument.reports

def run (W : CMatrix Wire Wire) : List Letter → CMatrix Wire Wire
  | [] => W
  | a :: u => run (a.instrument.branch a.report W) u

def branchMap (a : Letter) : HS.HermitianSpace Wire →L[ℝ] HS.HermitianSpace Wire :=
  HS.kraus (fun r => lift (a.instrument.operator a.report r))

theorem branch_matrix (a : Letter) (W : HS.HermitianSpace Wire) :
    HS.toMatrix (branchMap a W) = a.instrument.branch a.report (HS.toMatrix W) := by
  rw [branchMap,HS.toMatrix_kraus,Instrument.branch,apply_lift]

theorem forward_matrix (u : List Letter) (W : HS.HermitianSpace Wire) :
    HS.toMatrix (forward branchMap u W) = run (HS.toMatrix W) u := by
  induction u generalizing W with
  | nil => rfl
  | cons a u ih =>
    change HS.toMatrix (forward branchMap u (branchMap a W)) = _
    rw [ih,branch_matrix]
    rfl

def treeWord : (T : Protocol) → Leaves T → List Letter
  | .stop, _ => []
  | .step I next, ⟨o,l⟩ => ⟨I,o⟩ :: treeWord (next o) l

theorem tree_word_return (T : Protocol) (l : Leaves T) (W : CMatrix Wire Wire) :
    run W (treeWord T l) = InstrumentTrees.branch T l W := by
  induction T generalizing W with
  | stop => exact (branch_stop W l).symm
  | step I next ih =>
    rcases l with ⟨o,l⟩
    change run (I.branch o W) (treeWord (next o) l) = _
    rw [ih,branch_step]

def wordTree : List Letter → Protocol
  | [] => .stop
  | a :: u => .step a.instrument (fun _ => wordTree u)

def wordLeaf : (u : List Letter) → Leaves (wordTree u)
  | [] => ()
  | a :: u => ⟨a.report,wordLeaf u⟩

theorem word_tree_return (u : List Letter) : treeWord (wordTree u) (wordLeaf u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [wordTree,wordLeaf,treeWord,ih]

def futureSpan : Submodule ℝ (HS.HermitianSpace Wire) :=
  Observability.closure (heisenberg branchMap) native

/-- The exact represented all-future criterion includes every adaptive public
leaf, not only the nonselective channel obtained by forgetting it. -/
theorem closure_iff_tree_leaves (ρ σ : HS.HermitianSpace Wire) :
    futureSpan ≤ (stateDifference ρ σ).ker ↔
      ∀ (T : Protocol) (l : Leaves T),
        dephase (InstrumentTrees.branch T l (HS.toMatrix ρ)) =
          dephase (InstrumentTrees.branch T l (HS.toMatrix σ)) := by
  change Observability.closure (heisenberg branchMap) (LinearMap.range (HS.pinch controlLabel)) ≤
    (stateDifference ρ σ).ker ↔ _
  rw [closure_iff_future_matrices]
  constructor
  · intro h T l
    simpa only [forward_matrix,tree_word_return,pinching_return] using h (treeWord T l)
  · intro h u
    have ht := h (wordTree u) (wordLeaf u)
    rw [← tree_word_return,← tree_word_return,word_tree_return] at ht
    simpa only [forward_matrix,pinching_return] using ht

theorem future_sector_born_equal (ρ σ : HS.HermitianSpace Wire)
    (h : futureSpan ≤ (stateDifference ρ σ).ker) (T : Protocol) (l : Leaves T)
    (M N : Choi) (c : Qubit) :
    bornFinal M N (sectorEffect c) (InstrumentTrees.branch T l (HS.toMatrix ρ)) =
      bornFinal M N (sectorEffect c) (InstrumentTrees.branch T l (HS.toMatrix σ)) := by
  have he := (closure_iff_tree_leaves ρ σ).mp h T l
  rw [← Recombination.sector_readout_dephase M N _ c,
    ← Recombination.sector_readout_dephase M N (InstrumentTrees.branch T l (HS.toMatrix σ)) c,he]

def channelLetter (C : KrausChannel Final) : Letter := ⟨oneReport C,(0 : Fin 1)⟩

theorem channel_letter_return (C : KrausChannel Final) (W : CMatrix Wire Wire) :
    (channelLetter C).instrument.branch (channelLetter C).report W = apply C.operator W := rfl

def hTree : Protocol := wordTree [channelLetter Recombination.channel]
def hLeaf : Leaves hTree := wordLeaf [channelLetter Recombination.channel]

theorem h_leaf_return (W : CMatrix Wire Wire) :
    InstrumentTrees.branch hTree hLeaf W = Recombination.update W := by
  change InstrumentTrees.branch (wordTree [channelLetter Recombination.channel])
    (wordLeaf [channelLetter Recombination.channel]) W = _
  rw [← tree_word_return,word_tree_return]
  rfl

theorem h_leaf_probability_gap :
    (bornFinal identityChoi identityChoi (sectorEffect 0)
      (InstrumentTrees.branch hTree hLeaf WitnessModel.coherent)).re -
    (bornFinal identityChoi identityChoi (sectorEffect 0)
      (InstrumentTrees.branch hTree hLeaf WitnessModel.classical)).re = 1/2 := by
  simp only [h_leaf_return]
  exact Recombination.future_probability_gap

theorem strict_enlargement : native < futureSpan := by
  refine lt_of_le_of_ne (Observability.initial_le_closure (heisenberg branchMap) native) ?_
  intro heq
  have hc : futureSpan ≤
      (stateDifference HeisenbergClosure.coherentState HeisenbergClosure.classicalState).ker := by
    rw [← heq]
    intro x hx
    exact (native_readout_iff controlLabel _ _).mp HeisenbergClosure.initial_native_equal x hx
  have hf := future_sector_born_equal _ _ hc hTree hLeaf identityChoi identityChoi 0
  change bornFinal identityChoi identityChoi (sectorEffect 0)
      (InstrumentTrees.branch hTree hLeaf WitnessModel.coherent) =
    bornFinal identityChoi identityChoi (sectorEffect 0)
      (InstrumentTrees.branch hTree hLeaf WitnessModel.classical) at hf
  rw [h_leaf_return,h_leaf_return,Recombination.coherent_future_one,
    Recombination.classical_future_half] at hf
  norm_num at hf

def Restricted := {a : Letter // ∀ r,
  BlockKraus.BlockDiagonal Prod.snd (a.instrument.operator a.report r)}

def restrictedMap (a : Restricted) := branchMap a.val

theorem restricted_invariant : Observability.Invariant (heisenberg restrictedMap) native := by
  intro a x hx
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨z,rfl⟩ := hy
  let K := fun r => lift (a.val.instrument.operator a.val.report r)
  have hb (r) : BlockKraus.BlockDiagonal controlLabel (K r) :=
    FinalBlockChannels.lift_block _ (a.property r)
  refine ⟨HS.kraus (fun r => (K r).conjTranspose) z,?_⟩
  change HS.pinch controlLabel (HS.kraus (fun r => (K r).conjTranspose) z) =
    (HS.kraus K).adjoint (HS.pinch controlLabel z)
  rw [HS.kraus_adjoint]
  exact BlockKraus.hs_pinch_kraus controlLabel _
    (fun r => BlockKraus.adjoint_block controlLabel _ (hb r)) z

theorem restricted_closure : Observability.closure (heisenberg restrictedMap) native = native :=
  QuantumObservability.closure_eq_initial_of_invariant restrictedMap controlLabel restricted_invariant

theorem restricted_no_future_split (ρ σ : HS.HermitianSpace Wire)
    (h : HS.pinch controlLabel ρ = HS.pinch controlLabel σ) (u : List Restricted) :
    HS.pinch controlLabel (forward restrictedMap u ρ) =
      HS.pinch controlLabel (forward restrictedMap u σ) := by
  apply (closure_iff_future_pinched restrictedMap controlLabel ρ σ).mp _ u
  change Observability.closure (heisenberg restrictedMap) native ≤ (stateDifference ρ σ).ker
  rw [restricted_closure]
  intro x hx
  exact (native_readout_iff controlLabel ρ σ).mp h x hx

theorem forward_restricted (u : List Restricted) (ρ : HS.HermitianSpace Wire) :
    forward restrictedMap u ρ = forward branchMap (u.map Subtype.val) ρ := by
  induction u generalizing ρ with
  | nil => rfl
  | cons a u ih => exact ih _

def NonRecombining : Protocol → Prop
  | .stop => True
  | .step I next => (∀ o r, BlockKraus.BlockDiagonal Prod.snd (I.operator o r)) ∧
      ∀ o, NonRecombining (next o)

def restrictedWord : (T : Protocol) → NonRecombining T → Leaves T → List Restricted
  | .stop, _, _ => []
  | .step I next, h, ⟨o,l⟩ => ⟨⟨I,o⟩,h.1 o⟩ :: restrictedWord (next o) (h.2 o) l

theorem restricted_word_return (T : Protocol) (h : NonRecombining T) (l : Leaves T) :
    (restrictedWord T h l).map Subtype.val = treeWord T l := by
  induction T with
  | stop => rfl
  | step I next ih =>
    rcases l with ⟨o,l⟩
    simp only [restrictedWord,List.map_cons,treeWord,ih]

theorem restricted_tree_no_split (W V : CMatrix Wire Wire) (hW : W.IsHermitian)
    (hV : V.IsHermitian) (he : dephase W = dephase V)
    (T : Protocol) (hT : NonRecombining T) (l : Leaves T) :
    dephase (InstrumentTrees.branch T l W) = dephase (InstrumentTrees.branch T l V) := by
  have hp : HS.pinch controlLabel (rawState W hW) = HS.pinch controlLabel (rawState V hV) := by
    apply HS.toMatrix_injective
    exact he
  have hf := congrArg HS.toMatrix
    (restricted_no_future_split _ _ hp (restrictedWord T hT l))
  simpa only [HS.toMatrix_pinch,forward_restricted,forward_matrix,restricted_word_return,
    tree_word_return,raw_state_matrix,pinching_return] using hf

def computationalTree : Protocol := .step computationalInstrument (fun _ => .stop)

theorem computational_nonrecombining : NonRecombining computationalTree := by
  refine ⟨?_,fun _ => trivial⟩
  intro o r
  exact FinalBlockChannels.sector_effect_block o

theorem computational_selected_trace :
    Matrix.trace (InstrumentTrees.branch computationalTree ⟨(0 : Qubit),()⟩ WitnessModel.coherent) = 2 := by
  change Matrix.trace (InstrumentTrees.branch (.step computationalInstrument (fun _ => .stop))
    ⟨(0 : Qubit),()⟩ WitnessModel.coherent) = 2
  rw [branch_step,branch_stop]
  exact selected_trace_two

end SixBirdsQGGR.Process.InstrumentBranchObservability
