import SixBirdsQGGR.Process.StrategyCutJoint

/-! Arbitrary finite public alphabets are compiled by a proved enumeration.
The finite alphabet is a declared outcome type, not a hidden Kraus index.
Both directions of the public-path translation are explicit. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.Controller
open Process Process.LocalOperation
variable {I J O A : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq O]

def enumerated (h : Reported I J A) (hc : (forget h).complete) (next : A → Program J O) : Program I O :=
  .step (fun i : Fin (Fintype.card A) => h ((Fintype.equivFin A).symm i)) (by
    change (forget _).effect=1
    rw [forget_effect]
    rw [(Fintype.equivFin A).symm.sum_comp (fun a => (h a).effect)]
    rw [← forget_effect]
    exact hc) (fun i => next ((Fintype.equivFin A).symm i))

def enumeratedReports (h : Reported I J A) (hc : (forget h).complete) (next : A → Program J O) :
    Reports (enumerated h hc next) ≃ (a : A) × Reports (next a) :=
  Equiv.sigmaCongrLeft (β:=fun a : A => Reports (next a)) (Fintype.equivFin A).symm

theorem enumerated_output (h : Reported I J A) (hc : (forget h).complete)
    (next : A → Program J O) (X : CMatrix I I) :
    evaluate (enumerated h hc next) X=∑ a,evaluate (next a) ((h a).output X) := by
  change (∑ i:Fin (Fintype.card A),evaluate (next ((Fintype.equivFin A).symm i)) ((h ((Fintype.equivFin A).symm i)).output X))=_
  exact (Fintype.equivFin A).symm.sum_comp (fun a : A => evaluate (next a) ((h a).output X))

theorem enumerated_leaf (h : Reported I J A) (hc : (forget h).complete)
    (next : A → Program J O) (p : Reports (enumerated h hc next)) (X : CMatrix I I) :
    (leaf (enumerated h hc next) p).output X=
      (leaf (next (enumeratedReports h hc next p).1) (enumeratedReports h hc next p).2).output
        ((h (enumeratedReports h hc next p).1).output X) := compose_output _ _ X

theorem enumerated_sum {V : Type} [AddCommMonoid V]
    (h : Reported I J A) (hc : (forget h).complete) (next : A → Program J O)
    (F : (a : A) → Reports (next a) → V) :
    (∑ p : Reports (enumerated h hc next),
      F (enumeratedReports h hc next p).1 (enumeratedReports h hc next p).2)=
        ∑ a,∑ q : Reports (next a),F a q := by
  calc
    _ = ∑ q : (a : A) × Reports (next a),F q.1 q.2 :=
      (enumeratedReports h hc next).sum_comp (fun q => F q.1 q.2)
    _ = _ := Fintype.sum_sigma _

def identityHistory (I : Type) [Fintype I] [DecidableEq I] : History I I :=
  ofFamily (fun _ : Unit => (1:CMatrix I I))

theorem identity_complete : (identityHistory I).complete := by
  change (identityHistory I).effect=1
  rw [identityHistory,ofFamily_effect]
  simp

theorem identity_output (X : CMatrix I I) : (identityHistory I).output X=X := by
  rw [identityHistory,ofFamily_output]
  simp [krausMap]

end SixBirdsQGGR.Operational.Controller
