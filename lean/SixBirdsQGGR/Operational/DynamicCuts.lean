import SixBirdsQGGR.Foundation.DependentBind
import SixBirdsQGGR.Operational.SlotTree

/-! Heterogeneous reported cuts. Public alphabets and memory carriers are
derived data. Completeness is certified by operational effect sums only. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicCut
open Process Process.LocalOperation

structure Tail (I : Type) [Fintype I] [DecidableEq I] where
  R : Type
  [finiteR : Fintype R]
  [decR : DecidableEq R]
  leaf : R → History I Final
  complete : (∑ r,(leaf r).effect)=1

structure Middle (I : Type) [Fintype I] [DecidableEq I] where
  R : Type
  [finiteR : Fintype R]
  [decR : DecidableEq R]
  E : R → Type
  [finiteE : ∀ r,Fintype (E r)]
  [decE : ∀ r,DecidableEq (E r)]
  head : (r:R) → History I (Qubit×E r)
  complete : (∑ r,(head r).effect)=1
  tail : (r:R) → Qubit → Tail (Qubit×E r)

structure Prefix (I : Type) [Fintype I] [DecidableEq I] where
  R : Type
  [finiteR : Fintype R]
  [decR : DecidableEq R]
  E : R → Type
  [finiteE : ∀ r,Fintype (E r)]
  [decE : ∀ r,DecidableEq (E r)]
  head : (r:R) → History I (Qubit×E r)
  complete : (∑ r,(head r).effect)=1
  rest : (r:R) → Qubit → Middle (Qubit×E r)

attribute [instance] Tail.finiteR Tail.decR Middle.finiteR Middle.decR
  Middle.finiteE Middle.decE Prefix.finiteR Prefix.decR Prefix.finiteE Prefix.decE

variable {I : Type} [Fintype I] [DecidableEq I]

def Tail.evaluate (C:Tail I) (X:CMatrix I I) : CMatrix Final Final :=
  ∑ r,(C.leaf r).output X

def Middle.evaluate (C:Middle I) (b:Qubit) (k:History Qubit Qubit)
    (X:CMatrix I I) : CMatrix Final Final :=
  ∑ r,(C.tail r b).evaluate ((AssignedPorts.withMemory (E:=C.E r) k).output
    ((C.head r).output X))

def Prefix.evaluate (C:Prefix I) (a b:Qubit) (h k:History Qubit Qubit)
    (X:CMatrix I I) : CMatrix Final Final :=
  ∑ r,(C.rest r a).evaluate b k ((AssignedPorts.withMemory (E:=C.E r) h).output
    ((C.head r).output X))

def Tail.halt (h:History I Final) (hc:h.complete) : Tail I where
  R := Unit
  leaf := fun _ => h
  complete := by simpa using hc

def Middle.slot (D:Type) [Fintype D] [DecidableEq D]
    (next:Qubit → Tail (Qubit×D)) : Middle (Qubit×D) where
  R := Unit
  E := fun _ => D
  head := fun _ => Controller.identityHistory _
  complete := by simpa using (Controller.identity_complete (I:=Qubit×D))
  tail := fun _ => next

def Prefix.slot (E:Type) [Fintype E] [DecidableEq E]
    (next:Qubit → Middle (Qubit×E)) : Prefix (Qubit×E) where
  R := Unit
  E := fun _ => E
  head := fun _ => Controller.identityHistory _
  complete := by simpa using (Controller.identity_complete (I:=Qubit×E))
  rest := fun _ => next

variable {A : Type} [Fintype A] [DecidableEq A]
  {J : A → Type} [∀ a,Fintype (J a)] [∀ a,DecidableEq (J a)]

def Tail.bind (hs:(r:A) → History I (J r)) (hc:(∑ r,(hs r).effect)=1)
    (next:(r:A) → Tail (J r)) : Tail I where
  R := (r:A) × (next r).R
  leaf := fun p => compose ((next p.1).leaf p.2) (hs p.1)
  complete := bind_complete hs (fun r => (next r).leaf) hc (fun r => (next r).complete)

def Middle.bind (hs:(r:A) → History I (J r)) (hc:(∑ r,(hs r).effect)=1)
    (next:(r:A) → Middle (J r)) : Middle I where
  R := (r:A) × (next r).R
  E := fun p => (next p.1).E p.2
  head := fun p => compose ((next p.1).head p.2) (hs p.1)
  complete := bind_complete hs (fun r => (next r).head) hc (fun r => (next r).complete)
  tail := fun p => (next p.1).tail p.2

def Prefix.bind (hs:(r:A) → History I (J r)) (hc:(∑ r,(hs r).effect)=1)
    (next:(r:A) → Prefix (J r)) : Prefix I where
  R := (r:A) × (next r).R
  E := fun p => (next p.1).E p.2
  head := fun p => compose ((next p.1).head p.2) (hs p.1)
  complete := bind_complete hs (fun r => (next r).head) hc (fun r => (next r).complete)
  rest := fun p => (next p.1).rest p.2

theorem Tail.bind_evaluate (hs:(r:A) → History I (J r)) (hc:(∑ r,(hs r).effect)=1)
    (next:(r:A) → Tail (J r)) (X:CMatrix I I) :
    (Tail.bind hs hc next).evaluate X = ∑ r,(next r).evaluate ((hs r).output X) := by
  simp only [Tail.bind,Tail.evaluate,Fintype.sum_sigma,compose_output]

theorem Middle.bind_evaluate (hs:(r:A) → History I (J r)) (hc:(∑ r,(hs r).effect)=1)
    (next:(r:A) → Middle (J r)) (b:Qubit) (k:History Qubit Qubit) (X:CMatrix I I) :
    (Middle.bind hs hc next).evaluate b k X = ∑ r,(next r).evaluate b k ((hs r).output X) := by
  simp only [Middle.bind,Middle.evaluate,Fintype.sum_sigma,compose_output]

theorem Prefix.bind_evaluate (hs:(r:A) → History I (J r)) (hc:(∑ r,(hs r).effect)=1)
    (next:(r:A) → Prefix (J r)) (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    (Prefix.bind hs hc next).evaluate a b h k X = ∑ r,(next r).evaluate a b h k ((hs r).output X) := by
  simp only [Prefix.bind,Prefix.evaluate,Fintype.sum_sigma,compose_output]

end SixBirdsQGGR.Operational.DynamicCut
