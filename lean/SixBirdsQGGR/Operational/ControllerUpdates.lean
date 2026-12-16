import SixBirdsQGGR.Operational.ControllerPrograms

/-! Retained public records and actual syntax-level output updates. Erasure
returns every selected output; a future may read a report only on the retained
carrier. Postcomposition keeps the complete controller program lawful. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Controller
open Process Process.LocalOperation
variable {I O P : Type} [Fintype I] [Fintype O] [Fintype P]
  [DecidableEq I] [DecidableEq O] [DecidableEq P]

def recorded (T : Program I O) := PublicRecord.recorded (leaf T)

theorem recorded_complete (T : Program I O) : (forget (recorded T)).complete :=
  PublicRecord.recorded_complete (leaf T) (total_complete T)

theorem recorded_erasure (T : Program I O) (l : Reports T) (X : CMatrix I I) :
    (PublicRecord.erase (O:=O) (A:=Reports T)).output ((recorded T l).output X)=
      (leaf T l).output X := PublicRecord.erase_recorded (leaf T) l X

theorem recorded_total_erasure (T : Program I O) (X : CMatrix I I) :
    (PublicRecord.erase (O:=O) (A:=Reports T)).output ((forget (recorded T)).output X)=
      evaluate T X :=
  (PublicRecord.erase_forget_recorded (leaf T) X).trans (output_return T X)

def post : {I O P : Type} → [Fintype I] → [Fintype O] → [Fintype P] →
    [DecidableEq I] → [DecidableEq O] → [DecidableEq P] →
    Program I O → (g : History O P) → g.complete → Program I P
  | _,_,_,_,_,_,_,_,_, @Program.halt _ _ _ _ _ _ h hc, g, hg =>
      .halt (compose g h) (compose_complete g h hg hc)
  | _,_,_,_,_,_,_,_,_, @Program.step I J O fi fj fo di dj dO n h hc next, g, hg =>
      .step h hc (fun a => @post J O _ fj fo _ dj dO _ (next a) g hg)

theorem post_output (T : Program I O) (g : History O P) (hg : g.complete) (X : CMatrix I I) :
    evaluate (post T g hg) X=g.output (evaluate T X) := by
  induction T with
  | halt h hc => exact compose_output g h X
  | step h hc next ih =>
    simp only [post,evaluate,ih,PublicRecord.output_sum]

theorem post_square (T : Program I O) (g : History O P) (hg : g.complete) :
    (total (post T g hg)).signature=(compose g (total T)).signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  rw [output_return,compose_output,output_return,post_output]

theorem total_no_obstruction (T U : Program I O) (he : (total T).signature=(total U).signature) :
    ∀ X,evaluate T X=evaluate U X := by
  intro X
  rw [← output_return,← output_return]
  exact (signature_eq_iff_output _ _).mp he X

theorem post_signature_congr (T U : Program I O)
    (he : (total T).signature=(total U).signature) (g : History O P) (hg : g.complete) :
    (total (post T g hg)).signature=(total (post U g hg)).signature := by
  rw [post_square,post_square]
  exact compose_signature_congr g g _ _ rfl he

theorem recorded_controller_return (T : Program I O) (g : Reports T → History O P)
    (l : Reports T) (X : CMatrix I I) :
    (PublicRecord.controlled g).output ((recorded T l).output X)=
      (g l).output ((leaf T l).output X) :=
  PublicRecord.controlled_recorded (leaf T) g l X

end SixBirdsQGGR.Operational.Controller
