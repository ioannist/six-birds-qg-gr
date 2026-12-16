import SixBirdsQGGR.Operational.DynamicCuts
import SixBirdsQGGR.Process.DependentCutReturn

/-! An extracted heterogeneous cut constructs the P81 physical compiler data.
The later public alphabet includes the A outcome used to choose its type.
Incompatible padded reports remain declared, with exactly zero CP history. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicCut
open Process Process.LocalOperation

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def zeroHistory : History I O := ofFamily (fun _ : Fin 0 => (0:CMatrix O I))

theorem zero_effect : (zeroHistory (I:=I) (O:=O)).effect=0 := by
  simp [zeroHistory,ofFamily_effect]

theorem zero_output (X:CMatrix I I) : (zeroHistory (O:=O)).output X=0 := by
  simp [zeroHistory,ofFamily_output,krausMap]

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem output_zero (h:History I O) : h.output 0=0 := by
  simp [History.output,krausMap]

variable (C:Prefix I)

abbrev Alphabet (r:C.R) := (a:Qubit) × (C.rest r a).R
abbrev Memory (r:C.R) (s:(Alphabet C) r) := (C.rest r s.1).E s.2

def middle (r:C.R) (a:Qubit) (s:(Alphabet C) r) :
    History (Qubit×C.E r) (Qubit×(Memory C) r s) :=
  if s.1=a then (C.rest r s.1).head s.2 else zeroHistory

theorem middle_live (r:C.R) (a:Qubit) (m:(C.rest r a).R) :
    middle C r a ⟨a,m⟩=(C.rest r a).head m := by simp [middle]

theorem middle_off (r:C.R) (a:Qubit) (s:(Alphabet C) r) (ha:s.1≠a) :
    middle C r a s=zeroHistory := by simp [middle,ha]

theorem middle_complete (r:C.R) (a:Qubit) :
    (∑ s,(middle C r a s).effect)=1 := by
  classical
  rw [Fintype.sum_sigma,Finset.sum_eq_single a]
  · simpa [middle] using (C.rest r a).complete
  · intro c _ hc
    simp [middle,hc,zero_effect]
  · simp

theorem tail_complete {J:Type} [Fintype J] [DecidableEq J] (T:Tail J) :
    (forget T.leaf).complete := by
  change (forget T.leaf).effect=1
  rw [forget_effect]
  exact T.complete

def toData (ρ:Density I) : DependentCut.Data I C.R (Alphabet C) C.E (Memory C) where
  initial := ρ
  prepare := C.head
  prepare_complete := C.complete
  middle := middle C
  middle_complete := middle_complete C
  last := fun r s _ b => forget ((C.rest r s.1).tail s.2 b).leaf
  last_complete := fun _ _ _ _ => tail_complete _

theorem raw_return (ρ:Density I) (a b:Qubit) (h k:History Qubit Qubit)
    (X:CMatrix I I) :
    DependentCut.rawOutput (toData C ρ) a b h k X=C.evaluate a b h k X := by
  classical
  simp only [DependentCut.rawOutput,DependentCut.branchOutput,toData,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  have hoff (c:Qubit) (hc:c≠a) :
      (∑ s:(C.rest r c).R,
        (forget ((C.rest r c).tail s b).leaf).output
          ((AssignedPorts.withMemory (E:=(C.rest r c).E s) k).output
            ((middle C r a ⟨c,s⟩).output
              ((AssignedPorts.withMemory (E:=C.E r) h).output ((C.head r).output X)))))=0 := by
    simp only [middle,if_neg hc,zero_output,output_zero,Finset.sum_const_zero]
  rw [Finset.sum_eq_single a]
  · simp only [middle_live,forget_output,Middle.evaluate,Tail.evaluate]
  · intro c _ hc
    exact hoff c hc
  · simp

theorem compiled_return (ρ:Density I) (a b:Qubit) (h k:History Qubit Qubit)
    (X:CMatrix I I) :
    DependentCut.compiledOutput (toData C ρ) a b h k X=C.evaluate a b h k X := by
  rw [DependentCut.output_return,raw_return]

end SixBirdsQGGR.Operational.DynamicCut
