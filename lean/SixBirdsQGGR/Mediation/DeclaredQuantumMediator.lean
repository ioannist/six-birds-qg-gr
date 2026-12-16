import SixBirdsQGGR.Mediation.Tier3AdmissionAdapter

/-!
P4634 SOURCE ONLY. A declared finite-Hilbert quantum laboratory model.
The primitive type and its availability rule depend only on the original M,
not on the target U. A primitive is an A/G or B/G local isometry; there is no
direct A/B constructor. This MODEL declares these local isometries permitted.
It makes no assertion of unrestricted physical availability in nature.

An accepted arbitrary native schedule is reified into this fixed alphabet.
The finite declaration, admission and circuit dictionary are proved. One
schedule then serves every preparation and every supplied Tier-3 convention.
Persistence retains the explicit premise of Tier3AdmissionAdapter.Returns.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.DeclaredQuantumMediator
open FixedMediatorWords ProcessEmbedding Tier3AdmissionAdapter

universe u v w z c
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- Target-independent local laboratory primitives on the SAME original M.
The square isometry proof is carried by each actual local matrix. -/
structure Code (M : Type u) [Fintype M] [DecidableEq M] where
  lab : Lab
  operation : CMatrix (Qubit × M) (Qubit × M)
  unitary : IsEncoding operation

noncomputable instance codeDecidableEq : DecidableEq (Code M) := Classical.decEq _

def alphabet : NativeAlphabet (Code M) M :=
  ⟨Code.lab, Code.operation, Code.unitary⟩

/-- Availability rule of THIS declared quantum model, fixed before U is given.
It permits every square local isometry at either of the two laboratory tags. -/
def declaredQuantumPermitted (_ : Lab)
    (T : CMatrix (Qubit × M) (Qubit × M)) : Prop := IsEncoding T

theorem primitive_permitted (c : Code M) :
    declaredQuantumPermitted (alphabet.lab c) (alphabet.operation c) := c.unitary

/-- Every code is globally unitary with an untouched spectator. This stronger
all-code statement also applies to every finite schedule and declaration. -/
theorem primitive_local (c : Code M) :
    IsEncoding (globalOperation alphabet c) ∧
    (globalOperation alphabet c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ alphabet.operation c).submatrix agLayout agLayout ∨
     globalOperation alphabet c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ alphabet.operation c).submatrix bgLayout bgLayout) :=
  ⟨globalOperation_valid alphabet c, globalOperation_local alphabet c⟩

/-- Reification preserves the actual matrix and laboratory, not merely a
readout or a target-dependent name for the intended global operation. -/
def encode {NativeCode : Type c} (A : NativeAlphabet NativeCode M)
    (c : NativeCode) : Code M := ⟨A.lab c, A.operation c, A.unitary c⟩

theorem encode_lab {NativeCode : Type c} (A : NativeAlphabet NativeCode M)
    (c : NativeCode) : alphabet.lab (encode A c) = A.lab c := rfl

theorem encode_operation {NativeCode : Type c} (A : NativeAlphabet NativeCode M)
    (c : NativeCode) : alphabet.operation (encode A c) = A.operation c := rfl

def schedule {NativeCode : Type c} (A : NativeAlphabet NativeCode M)
    (s : List NativeCode) : List (Code M) := s.map (encode A)

def declared {NativeCode : Type c} (A : NativeAlphabet NativeCode M)
    (s : List NativeCode) : Finset (Code M) := (schedule A s).toFinset

theorem schedule_length {NativeCode : Type c} (A : NativeAlphabet NativeCode M)
    (s : List NativeCode) : (schedule A s).length = s.length := List.length_map (encode A)

/-- Membership and model permission are earned for the actual finite schedule.
No external declaration or admission witness remains as an input. -/
theorem scheduled_admission {NativeCode : Type c} (A : NativeAlphabet NativeCode M)
    (s : List NativeCode) :
    ScheduledAdmission alphabet (schedule A s) (declared A s) declaredQuantumPermitted := by
  constructor
  · intro c hc
    exact List.mem_toFinset.mpr hc
  · intro c hc
    exact primitive_permitted c

theorem circuit_dictionary {NativeCode : Type c} (A : NativeAlphabet NativeCode M)
    (s : List NativeCode) : circuit alphabet (schedule A s) = circuit A s :=
  mapped_circuit A alphabet (encode A) s
    (fun c _ => encode_lab A c) (fun c _ => encode_operation A c)

/-- All channel, conditional, observation and selected-score returns come from
the proved operator dictionary and the accepted Tier-3 assembly theorem. -/
theorem returns_of_native_circuit {NativeCode : Type c}
    (A : NativeAlphabet NativeCode M) (s : List NativeCode)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    {K : Type v} [Fintype K] [DecidableEq K]
    {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    {O : Type z} [Fintype O] (C : Convention M F O)
    (hc : circuit A s = ControlledSchur.controlled U) :
    Returns alphabet (schedule A s) U hU C := by
  apply returns_of_circuit
  exact (circuit_dictionary A s).trans hc

/-- Every four-unitary table on every original M of dimension at least two.
The residual root and native synthesis are obtained from the accepted realizer,
before K/F/O/C are introduced. Thus ONE admitted finite schedule, independent
of sigma and of the entire Tier-3 convention, has every Returns clause.
The declaration and the all-code locality theorem are independent of C too. -/
theorem exists_declared_schedule (hM : 2 ≤ Fintype.card M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    ∃ s : List (Code M),
      ScheduledAdmission alphabet s s.toFinset declaredQuantumPermitted ∧
      (∀ {K : Type v} [Fintype K] [DecidableEq K]
        {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
        {O : Type z} [Fintype O] (C : Convention M F O),
        Returns alphabet s U hU C) := by
  obtain ⟨S, hS, _hSq, hc, _⟩ := ArbitraryNativeBridge.exists_native_realizer.{u, z} hM U hU
  let A := ArbitraryNativeBridge.finiteAlphabet hM U hU S hS
  let s := ArbitraryNativeBridge.finiteSchedule M
  refine ⟨schedule A s, scheduled_admission A s, ?_⟩
  intro K _ _ F _ _ O _ C
  exact returns_of_native_circuit A s U hU C hc

/-- The residual-I branch uses the original M and the accepted two-gate
construction. No singleton dimension replacement is made. It applies in
particular to every singleton M satisfying its exact residual criterion. -/
theorem residual_one_declared_schedule
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U = 1) :
    let s := schedule (SingletonCarrierCriterion.twoAlphabet U hU)
      SingletonCarrierCriterion.twoSchedule
    ScheduledAdmission alphabet s s.toFinset declaredQuantumPermitted ∧
    (∀ {K : Type v} [Fintype K] [DecidableEq K]
      {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
      {O : Type z} [Fintype O] (C : Convention M F O),
      Returns alphabet s U hU C) := by
  dsimp only
  refine ⟨scheduled_admission _ _, ?_⟩
  intro K _ _ F _ _ O _ C
  exact (singleton_positive_adapter U hU hr C alphabet
    (encode (SingletonCarrierCriterion.twoAlphabet U hU))
    (declared (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule)
    declaredQuantumPermitted (fun _ _ => rfl) (fun _ _ => rfl)
    (scheduled_admission _ _)).2

/-- The richer alphabet does not evade the accepted singleton obstruction:
every local quantum schedule fails even the plus-product return when residual
is nonidentity. Model admission cannot manufacture the missing mediator. -/
theorem singleton_negative_control (hM : Fintype.card M = 1)
    (s : List (Code M)) (sigma : Density M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U ≠ 1) :
    ((nativeState alphabet s (Classification.productInput.tensor sigma)).marginalRight).matrix ≠
      (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix :=
  Tier3AdmissionAdapter.singleton_negative_control hM alphabet s sigma U hU hr

end SixBirdsQGGR.Mediation.DeclaredQuantumMediator

#print axioms SixBirdsQGGR.Mediation.DeclaredQuantumMediator.primitive_local
#print axioms SixBirdsQGGR.Mediation.DeclaredQuantumMediator.scheduled_admission
#print axioms SixBirdsQGGR.Mediation.DeclaredQuantumMediator.circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.DeclaredQuantumMediator.returns_of_native_circuit
#print axioms SixBirdsQGGR.Mediation.DeclaredQuantumMediator.exists_declared_schedule
#print axioms SixBirdsQGGR.Mediation.DeclaredQuantumMediator.residual_one_declared_schedule
#print axioms SixBirdsQGGR.Mediation.DeclaredQuantumMediator.singleton_negative_control
end
