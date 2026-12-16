import SixBirdsQGGR.Process.OperationReports
import SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality

/-! An actual F45 application on finite quantum operation histories. The local
quotient is the full PSD CP Choi map, with constructed surjectivity. Native
operator-sum outputs and chronological update squares are proved first. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalOperation
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality
variable {I O P A : Type} [Fintype I] [Fintype O] [Fintype P] [Fintype A]
  [DecidableEq I] [DecidableEq O] [DecidableEq P]

theorem operation_locality : LocalToDomain (History.signature (I:=I) (O:=O)) History.output := by
  refine ⟨fun M => action M.val,?_⟩
  funext h X
  exact (output_return h X).symm

theorem operation_no_obstruction :
    LocalityObstructionEmpty (History.signature (I:=I) (O:=O)) History.output :=
  (locality_iff_no_obstruction _ _ signature_surjective).mp operation_locality

theorem post_dynamic_locality (g : History O P) :
    DynamicLocality (History.signature (I:=I) (O:=O)) (compose g) History.signature := by
  refine ⟨postSignature g,?_⟩
  funext h
  exact (post_square g h).symm

theorem pre_dynamic_locality (g : History I O) :
    DynamicLocality (History.signature (I:=O) (O:=P)) (fun h => compose h g) History.signature := by
  refine ⟨preSignature g,?_⟩
  funext h
  exact (pre_square h g).symm

theorem word_dynamic_locality (gs : List (History O O)) :
    DynamicLocality (History.signature (I:=I) (O:=O)) (postWord gs) History.signature := by
  refine ⟨signatureWord gs,?_⟩
  funext h
  exact (word_square gs h).symm

theorem word_no_obstruction (gs : List (History O O)) :
    DynamicLocalityObstructionEmpty (History.signature (I:=I) (O:=O)) (postWord gs) History.signature :=
  (dynamic_locality_iff_no_obstruction _ _ _ signature_surjective).mp (word_dynamic_locality gs)

theorem reports_locality : LocalToDomain (reportSignature (I:=I) (O:=O) (A:=A))
    (fun h a => (h a).output) := by
  refine ⟨fun M a => action (M a).val,?_⟩
  funext h a X
  exact (output_return (h a) X).symm

theorem reports_no_obstruction : LocalityObstructionEmpty (reportSignature (I:=I) (O:=O) (A:=A))
    (fun h a => (h a).output) :=
  (locality_iff_no_obstruction _ _ report_signature_surjective).mp reports_locality

theorem report_words_dynamic_locality (gs : A → List (History O O)) :
    DynamicLocality (reportSignature (I:=I) (O:=O)) (reportWords gs) reportSignature := by
  refine ⟨fun M a => signatureWord (gs a) (M a),?_⟩
  funext h a
  exact (word_square (gs a) (h a)).symm

theorem instrument_locality : LocalToDomain (instrumentSignature (I:=I) (O:=O) (A:=A))
    (fun h a => (h.val a).output) := by
  refine ⟨fun M a => action (M.val a).val,?_⟩
  funext h a X
  exact (output_return (h.val a) X).symm

theorem instrument_no_obstruction :
    LocalityObstructionEmpty (instrumentSignature (I:=I) (O:=O) (A:=A))
      (fun h a => (h.val a).output) :=
  (locality_iff_no_obstruction _ _ instrument_signature_surjective).mp instrument_locality

end SixBirdsQGGR.Process.LocalOperation
