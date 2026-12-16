import SixBirdsQGGR.Operational.SlotTreePathReturn

/-! The compiled complete final history is decoded back into the original
operation-tree public labels by a complete classical relabeling channel.
All quantum entries and arbitrary readouts retain their original meaning. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.SlotTree
open Process Process.LocalOperation
variable {E D I : Type} [Fintype E] [Fintype D] [Fintype I]
  [DecidableEq E] [DecidableEq D] [DecidableEq I]

abbrev FullPaths (T : Tree E D .before I) := (a : Qubit) × (b : Qubit) × Paths T a b
instance fullPathsFintype (T : Tree E D .before I) : Fintype (FullPaths T) :=
  inferInstanceAs (Fintype ((a : Qubit) × (b : Qubit) × Paths T a b))
instance fullPathsDecidableEq (T : Tree E D .before I) : DecidableEq (FullPaths T) := Classical.decEq _

def fullEquiv (T : Tree E D .before I) (ρ : Density I) :
    StrategyCut.FullReport (toData T ρ) ≃ FullPaths T where
  toFun p := ⟨p.1.2.1,p.2.1,codeEquiv T p.1.2.1 p.2.1 ⟨p.1.1,p.1.2.2,p.2.2⟩⟩
  invFun p :=
    let q := (codeEquiv T p.1 p.2.1).symm p.2.2
    ⟨⟨q.1,p.1,q.2.1⟩,p.2.1,q.2.2⟩
  left_inv p := by
    rcases p with ⟨⟨p,a,l⟩,b,m⟩
    exact congrArg (fun q : Codes .before (extract T) a b =>
      (⟨⟨q.1,a,q.2.1⟩,b,q.2.2⟩ : StrategyCut.FullReport (toData T ρ)))
        ((codeEquiv T a b).left_inv ⟨p,l,m⟩)
  right_inv p := by
    rcases p with ⟨a,b,p⟩
    exact congrArg (fun q : Paths T a b => (⟨a,b,q⟩ : FullPaths T))
      ((codeEquiv T a b).right_inv p)

def relabel (T : Tree E D .before I) (ρ : Density I) :
    History (Final×StrategyCut.FullReport (toData T ρ)) (Final×FullPaths T) :=
  PublicRecord.controlled (fun p => PublicRecord.tagged (fullEquiv T ρ p))

theorem relabel_complete (T : Tree E D .before I) (ρ : Density I) : (relabel T ρ).complete :=
  PublicRecord.controlled_complete _ (fun p => PublicRecord.tagged_complete _)

def recordedOutput (T : Tree E D .before I) (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix I I) : CMatrix (Final×FullPaths T) (Final×FullPaths T) :=
  ∑ p : Paths T a b,PublicRecord.tag (O:=Final) (⟨a,b,p⟩ : FullPaths T)*pathOutput T a b p h k X*
    (PublicRecord.tag (O:=Final) (⟨a,b,p⟩ : FullPaths T)).conjTranspose

theorem recorded_return (T : Tree E D .before I) (ρ : Density I) (a b : Qubit)
    (h k : History Qubit Qubit) (X : CMatrix I I) :
    (relabel T ρ).output (StrategyCut.compiledRecordedOutput (toData T ρ) a b h k X)=
      recordedOutput T a b h k X := by
  rw [StrategyCut.recorded_output_return]
  simp only [StrategyCut.rawRecordedOutput,PublicRecord.output_sum,relabel,
    PublicRecord.controlled_tagged,PublicRecord.tagged_output]
  have he := path_readout_return T a b h k X (fun p Y =>
    PublicRecord.tag (O:=Final) (⟨a,b,p⟩ : FullPaths T)*Y*
      (PublicRecord.tag (O:=Final) (⟨a,b,p⟩ : FullPaths T)).conjTranspose)
  simpa only [Codes,Fintype.sum_sigma,compiledPathOutput,StrategyCut.pathOutput,
    StrategyCut.middleOutput,toData,fullEquiv,Equiv.coe_fn_mk,recordedOutput] using he

theorem recorded_erasure (T : Tree E D .before I) (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix I I) :
    (PublicRecord.erase (O:=Final) (A:=FullPaths T)).output (recordedOutput T a b h k X)=
      evaluate T a b h k X := by
  simp only [recordedOutput,PublicRecord.output_sum,PublicRecord.erase_tagged,path_forget]

theorem recorded_effect_return (T : Tree E D .before I) (ρ : Density I) (a b : Qubit)
    (h k : History Qubit Qubit) (X : CMatrix I I)
    (G : CMatrix (Final×FullPaths T) (Final×FullPaths T)) :
    Matrix.trace (G*(relabel T ρ).output (StrategyCut.compiledRecordedOutput (toData T ρ) a b h k X))=
      Matrix.trace (G*recordedOutput T a b h k X) := by rw [recorded_return]

end SixBirdsQGGR.Operational.SlotTree
