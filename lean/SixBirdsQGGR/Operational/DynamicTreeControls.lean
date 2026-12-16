import SixBirdsQGGR.Operational.DynamicTreeCodes
import SixBirdsQGGR.Operational.DynamicCutData

/-! Constructed heterogeneous trees retain zero public branches. The live
source changes both the second-cut alphabet and its actual memory dimension
with the first lab report; no desired compiler return is a constructor field. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicTree.Controls
open Process Process.LocalOperation
open SlotTree (Stage)

variable {s : Stage} {I O : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

theorem path_zero (T : Tree s I) (a b : Qubit) (p : Paths T a b)
    (h k : History Qubit Qubit) : pathOutput T a b p h k 0 = 0 := by
  induction T with
  | finish g hc => exact DynamicCut.output_zero g
  | step R J hs hc next ih =>
      simp only [pathOutput,DynamicCut.output_zero]
      exact ih p.1 p.2
  | first E next ih =>
      simp only [pathOutput,DynamicCut.output_zero]
      exact ih a p
  | second D next ih =>
      simp only [pathOutput,DynamicCut.output_zero]
      exact ih b p

def splitHistory (r : Bool) : History I I :=
  if r then DynamicCut.zeroHistory else Controller.identityHistory I

theorem split_complete : (∑ r : Bool,(splitHistory (I:=I) r).effect) = 1 := by
  simp only [Fintype.sum_bool,splitHistory,ite_true,DynamicCut.zero_effect,zero_add]
  exact Controller.identity_complete

def zeroSplit (next : Bool → Tree s I) : Tree s I :=
  .step Bool (fun _ => I) splitHistory split_complete next

theorem zero_split_path (next : Bool → Tree s I) (a b : Qubit)
    (p : Paths (next true) a b) (h k : History Qubit Qubit) (X : CMatrix I I) :
    pathOutput (zeroSplit next) a b ⟨true,p⟩ h k X = 0 := by
  simp only [zeroSplit,pathOutput,splitHistory,ite_true,DynamicCut.zero_output]
  exact path_zero (next true) a b p h k

theorem zero_split_code (next : Bool → Tree s I) (a b : Qubit)
    (p : Paths (next true) a b) (h k : History Qubit Qubit) (X : CMatrix I I) :
    codeOutput (extract (zeroSplit next)) a b
      ((codeEquiv (zeroSplit next) a b).symm ⟨true,p⟩) h k X = 0 := by
  rw [code_path_return,(codeEquiv (zeroSplit next) a b).apply_symm_apply]
  exact zero_split_path next a b p h k X

/-- A concrete complete rectangular reset channel, from every input carrier. -/
def resetHistory (o : O) : History I O :=
  ofFamily (fun i : I => Matrix.single o i (1 : ℂ))

theorem reset_complete (o : O) : (resetHistory (I:=I) o).complete := by
  change (resetHistory o).effect = 1
  rw [resetHistory,ofFamily_effect]
  simp only [Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,mul_one]
  exact Matrix.sum_single_one

abbrev Memory (a : Qubit) := Fin (a.val + 1)

def middleHistory (a : Qubit) (r : Memory a) : History Final (Qubit × Memory a) :=
  if r = 0 then resetHistory (0,0) else DynamicCut.zeroHistory

theorem middle_complete (a : Qubit) : (∑ r,(middleHistory a r).effect) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simpa only [middleHistory,if_pos rfl] using
      (reset_complete (I:=Final) (O:=Qubit × Memory a) (0,0))
  · intro r _ hr
    simp only [middleHistory,if_neg hr,DynamicCut.zero_effect]
  · simp

def adaptiveMiddle (a : Qubit) : Tree .middle Final :=
  .step (Memory a) (fun _ => Qubit × Memory a) (middleHistory a) (middle_complete a)
    (fun _ => .second (Memory a) (fun _ =>
      .finish (resetHistory (I:=Qubit × Memory a) (O:=Final) (0,0)) (reset_complete _)))

def adaptiveCore : Tree .before Final := .first Qubit adaptiveMiddle

def middleReport (a : Qubit) : ((extract adaptiveCore).rest () a).R := ⟨0,()⟩

theorem second_alphabet_card (a : Qubit) :
    Fintype.card ((extract adaptiveCore).rest () a).R = a.val + 1 := by
  change Fintype.card ((r : Memory a) × Unit) = a.val + 1
  simp [Memory]

theorem second_memory_card (a : Qubit) :
    Fintype.card (((extract adaptiveCore).rest () a).E (middleReport a)) = a.val + 1 := by
  change Fintype.card (Memory a) = a.val + 1
  simp [Memory]

/-- Both actual second-cut public alphabets and memory dimensions vary with A. -/
theorem second_cut_varies :
    Fintype.card ((extract adaptiveCore).rest () 0).R = 1 ∧
    Fintype.card ((extract adaptiveCore).rest () 1).R = 2 ∧
    Fintype.card (((extract adaptiveCore).rest () 0).E (middleReport 0)) = 1 ∧
    Fintype.card (((extract adaptiveCore).rest () 1).E (middleReport 1)) = 2 := by
  simp only [second_alphabet_card,second_memory_card]
  norm_num

def tree : Tree .before Final := zeroSplit (fun _ => adaptiveCore)
def missingPath (a b : Qubit) : Paths tree a b := ⟨true,0,()⟩
def livePath (a b : Qubit) : Paths tree a b := ⟨false,0,()⟩

theorem paths_distinct (a b : Qubit) : missingPath a b ≠ livePath a b := by
  intro he
  have h := congrArg Sigma.fst he
  change true = false at h
  cases h

theorem zero_path (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix Final Final) :
    pathOutput tree a b (missingPath a b) h k X = 0 :=
  zero_split_path (fun _ : Bool => adaptiveCore) a b ⟨0,()⟩ h k X

theorem coded_zero_path (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix Final Final) :
    codeOutput (extract tree) a b ((codeEquiv tree a b).symm (missingPath a b)) h k X = 0 :=
  zero_split_code (fun _ : Bool => adaptiveCore) a b ⟨0,()⟩ h k X

/-- The other original report is a live complete path for complete slot maps. -/
theorem live_trace (a b : Qubit) (h k : History Qubit Qubit)
    (hh : h.complete) (hk : k.complete) (X : CMatrix Final Final) :
    Matrix.trace (pathOutput tree a b (livePath a b) h k X) = Matrix.trace X := by
  simp only [tree,zeroSplit,livePath,pathOutput,adaptiveCore,adaptiveMiddle,
    splitHistory,middleHistory,ite_true,Bool.false_eq_true,ite_false,Controller.identity_output]
  simp only [History.output]
  rw [trace_krausMap _ (reset_complete (I:=Qubit × Memory a) (O:=Final) (0,0)),
    trace_krausMap _ (AssignedPorts.memory_complete k hk),
    trace_krausMap _ (reset_complete (I:=Final) (O:=Qubit × Memory a) (0,0)),
    trace_krausMap _ (AssignedPorts.memory_complete h hh)]

end SixBirdsQGGR.Operational.DynamicTree.Controls
