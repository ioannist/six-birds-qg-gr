import SixBirdsQGGR.Mediation.FullTier3RecordTransport
import SixBirdsQGGR.Mediation.SingletonCarrierCriterion

/-! P2884 SOURCE ONLY. Actual external local matrices/schedule are consumed.
No record input assumes circuit, channel, conditional state, recovery return,
SEP or classicality. Model admission and persistence remain transparent premises.
The selected task score is transported exactly; Tier-1 optimization over all
pointer algebras, and non-Hilbert comparator semantics, are separate duties. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.Tier3AdmissionAdapter
open FixedMediatorWords ProcessEmbedding FullTier3RecordTransport

universe u v w z c d
variable {M : Type u} [Fintype M] [DecidableEq M]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
variable {O : Type z} [Fintype O]

/-- The exact declared Tier-3 fragment/task/time conventions. Loss includes
its selected task/prior/label convention; no change of task occurs in returns.
The path-diagonal pointer candidate is fixed by Path, not optimized here. -/
structure Convention (M : Type u) [Fintype M] [DecidableEq M]
    (F : K → Type w) [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    (O : Type z) [Fintype O] where
  layout : M ≃ ∀ k, F k
  access : ℕ → ∀ s : Finset K, KrausChannel (Fragment F s)
  effect : ℕ → ∀ s : Finset K, O → CMatrix (Fragment F s) (Fragment F s)
  legal : ∀ n s, Classification.LegalPOVM (effect n s)
  future : ℕ → KrausChannel M
  loss : ℕ → Loss F
  eligible : Finset (Finset K)
  tolerance : ℝ
  times : Finset ℕ
  domain : CMatrix M M → Prop

def Convention.readouts (C : Convention M F O) : Readouts M F O :=
  readoutFamily C.layout C.access C.effect C.legal

/-- Admission is on the ACTUAL lab and pair-local matrix. This does not assert
that every local unitary is available. Membership is in the selected external
opcode set and is checked only for the actual chronological schedule. -/
def ScheduledAdmission {Code : Type c} [DecidableEq Code]
    (A : NativeAlphabet Code M) (schedule : List Code) (declared : Finset Code)
    (admitted : Lab → CMatrix (Qubit × M) (Qubit × M) → Prop) : Prop :=
  (∀ c ∈ schedule, c ∈ declared) ∧
  (∀ c ∈ declared, admitted (A.lab c) (A.operation c))

/-- Generic-M replacement for the old qubit-only admission consumer.
Spectator identity and global unitarity are proved, not physical hypotheses. -/
theorem scheduled_local_unitary_admitted {Code : Type c} [DecidableEq Code]
    (A : NativeAlphabet Code M) (schedule : List Code) (declared : Finset Code)
    (admitted : Lab → CMatrix (Qubit × M) (Qubit × M) → Prop)
    (ha : ScheduledAdmission A schedule declared admitted) :
    ∀ c ∈ schedule,
      c ∈ declared ∧ admitted (A.lab c) (A.operation c) ∧
      IsEncoding (globalOperation A c) ∧
      (globalOperation A c = ((1 : CMatrix Qubit Qubit) ⊗ₖ A.operation c).submatrix agLayout agLayout ∨
       globalOperation A c = ((1 : CMatrix Qubit Qubit) ⊗ₖ A.operation c).submatrix bgLayout bgLayout) := by
  intro c hc
  exact ⟨ha.1 c hc, ha.2 c (ha.1 c hc), globalOperation_valid A c, globalOperation_local A c⟩

/-- Only scheduled lab/matrix identifications are needed. Extra external codes
may have arbitrary lawful local matrices and need never be physically admitted. -/
theorem mapped_circuit {Code : Type c} {ExternalCode : Type d}
    (A : NativeAlphabet Code M) (B : NativeAlphabet ExternalCode M)
    (f : Code → ExternalCode) (schedule : List Code)
    (hl : ∀ c ∈ schedule, B.lab (f c) = A.lab c)
    (ho : ∀ c ∈ schedule, B.operation (f c) = A.operation c) :
    circuit B (schedule.map f) = circuit A schedule := by
  revert hl ho
  induction schedule with
  | nil => intro hl ho; rfl
  | cons c s ih =>
    intro hl ho
    have htail : circuit B (s.map f) = circuit A s :=
      ih (fun t ht => hl t (List.mem_cons_of_mem c ht))
        (fun t ht => ho t (List.mem_cons_of_mem c ht))
    have hg : globalOperation B (f c) = globalOperation A c := by
      unfold globalOperation
      rw [hl c (List.mem_cons_self), ho c (List.mem_cons_self)]
    change circuit B (s.map f) * globalOperation B (f c) = circuit A s * globalOperation A c
    rw [htail, hg]

/-- This is an OUTPUT proposition; none of its fields is a model hypothesis. -/
structure Returns {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (C : Convention M F O) : Prop where
  operator : circuit A schedule = ControlledSchur.controlled U
  all_joint : ∀ T : CMatrix (Whole M) (Whole M),
    circuit A schedule * T * (circuit A schedule)ᴴ =
      ControlledSchur.controlled U * T * (ControlledSchur.controlled U)ᴴ
  all_schur : ∀ (R : CMatrix Path Path) (S : CMatrix M M),
    partialTraceRight (circuit A schedule * (R ⊗ₖ S) * (circuit A schedule)ᴴ) =
      ControlledSchur.schur (ControlledSchur.gram S U) R
  native_joint : ∀ tau : Density (Whole M), (nativeState A schedule tau).matrix =
    ControlledSchur.controlled U * tau.matrix * (ControlledSchur.controlled U)ᴴ
  channel : ∀ (rho : Density Path) (sigma : Density M),
    ((nativeState A schedule (rho.tensor sigma)).marginalRight).matrix =
      ((ControlledSchur.channel sigma U hU).apply rho).matrix
  conditional : ∀ (sigma : Density M) x,
    nativeBlocks A schedule sigma x = (stage0Conditional U hU sigma x).matrix
  whole_effect : ∀ (sigma : Density M) x (E : CMatrix M M),
    (Matrix.trace (E * nativeBlocks A schedule sigma x)).re =
      Classification.born (stage0Conditional U hU sigma x) E
  observations : ∀ sigma : Density M,
    FullTier3RecordTransport.observations C.readouts C.future (nativeBlocks A schedule sigma) =
    FullTier3RecordTransport.observations C.readouts C.future
      (fun x => (stage0Conditional U hU sigma x).matrix)
  born : ∀ (sigma : Density M) n s x o,
    probabilityTable C.readouts C.future (nativeBlocks A schedule sigma) n s x o =
      Classification.born ((C.readouts n s).accessState
        ((C.future n).apply (stage0Conditional U hU sigma x))) (C.effect n s o)
  recovery : ∀ (sigma : Density M) n s,
    Recoverable (C.loss n)
      (FullTier3RecordTransport.observations C.readouts C.future (nativeBlocks A schedule sigma) n)
      C.tolerance s ↔
    Recoverable (C.loss n) (FullTier3RecordTransport.observations C.readouts C.future
      (fun x => (stage0Conditional U hU sigma x).matrix) n) C.tolerance s
  redundancy : ∀ (sigma : Density M) n,
    FullTier3RecordTransport.redundancy C.eligible (Recoverable (C.loss n)
      (FullTier3RecordTransport.observations C.readouts C.future (nativeBlocks A schedule sigma) n)
      C.tolerance) =
    FullTier3RecordTransport.redundancy C.eligible (Recoverable (C.loss n)
      (FullTier3RecordTransport.observations C.readouts C.future
        (fun x => (stage0Conditional U hU sigma x).matrix) n) C.tolerance)
  persistence : ScorePersists C.readouts C.future C.loss C.eligible C.domain C.times →
    ∀ sigma : Density M, (∀ x, C.domain (stage0Conditional U hU sigma x).matrix) →
    ∀ n ∈ C.times,
      FullTier3RecordTransport.redundancy C.eligible (Recoverable (C.loss n)
        (FullTier3RecordTransport.observations C.readouts C.future (nativeBlocks A schedule sigma) n)
        C.tolerance) =
      FullTier3RecordTransport.redundancy C.eligible (Recoverable (C.loss 0)
        (baselineObservations C.readouts (fun x => (stage0Conditional U hU sigma x).matrix)) C.tolerance)

/-- Assembly helper. The main constructors below independently derive hc;
this helper alone is explicitly conditional on the circuit dictionary. -/
theorem returns_of_circuit {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (C : Convention M F O)
    (hc : circuit A schedule = ControlledSchur.controlled U) : Returns A schedule U hU C := by
  have hcond (sigma : Density M) (x : Path) :
      nativeBlocks A schedule sigma x = (stage0Conditional U hU sigma x).matrix := by
    change pathBlock (circuit A schedule * ((pathDensity x).matrix ⊗ₖ sigma.matrix) *
      (circuit A schedule)ᴴ) x = _
    rw [hc]
    ext m n
    change (ControlledSchur.controlled U * ((pathDensity x).matrix ⊗ₖ sigma.matrix) *
      (ControlledSchur.controlled U)ᴴ) (x,m) (x,n) = _
    rw [ControlledSchur.controlled_conjugation_entry]
    change ((if x=x then (1 : ℂ) else 0) * star (if x=x then (1 : ℂ) else 0)) *
      (U x * sigma.matrix * (U x)ᴴ) m n = (U x * sigma.matrix * (U x)ᴴ) m n
    simp only [if_pos rfl, ite_true, star_one, one_mul]
  refine ⟨hc, ?_, ?_, ?_, ?_, hcond, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T; rw [hc]
  · intro R S; rw [hc]; exact ControlledSchur.partial_trace_schur U R S
  · intro tau
    change circuit A schedule * tau.matrix * (circuit A schedule)ᴴ = _
    rw [hc]
  · intro rho sigma
    change partialTraceRight (circuit A schedule * (rho.matrix ⊗ₖ sigma.matrix) *
      (circuit A schedule)ᴴ) = _
    rw [hc]
    exact (ControlledSchur.channel_density_matrix sigma U hU rho).symm
  · intro sigma x E
    rw [hcond sigma x]
    rfl
  · intro sigma
    exact native_observations A schedule U hU sigma (hcond sigma) C.readouts C.future
  · intro sigma
    exact native_probability A schedule U hU sigma (hcond sigma) C.readouts C.future
  · intro sigma
    exact native_recoverable A schedule U hU sigma (hcond sigma) C.readouts C.future C.loss C.tolerance
  · intro sigma
    exact native_redundancy A schedule U hU sigma (hcond sigma) C.readouts C.future
      C.loss C.eligible C.tolerance
  · intro hp sigma hin n hn
    rw [native_redundancy A schedule U hU sigma (hcond sigma) C.readouts C.future
      C.loss C.eligible C.tolerance n]
    exact external_redundancy_persistence C.readouts C.future C.loss C.eligible C.domain
      C.times hp _ hin C.tolerance n hn

/-- Every original-M legal POVM is retained, independently of which physical
fragment POVMs were selected by the external instance. -/
theorem same_whole_POVM {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (C : Convention M F O)
    (hr : Returns A schedule U hU C) {Y : Type*} [Fintype Y]
    (sigma : Density M) (E : Y → CMatrix M M) (hE : Classification.LegalPOVM E) :
    Classification.LegalPOVM E ∧ ∀ x y,
      (Matrix.trace (E y * nativeBlocks A schedule sigma x)).re =
        Classification.born (stage0Conditional U hU sigma x) (E y) :=
  ⟨hE, fun x y => hr.whole_effect sigma x (E y)⟩

/-- The accepted narrower fixed-readout/iterated-channel premise is also
consumable, without identifying it with rotating/full-score persistence. -/
theorem fixed_readout_persistence {Code : Type c} (A : NativeAlphabet Code M)
    (schedule : List Code) (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (C : Convention M F O) (hr : Returns A schedule U hU C)
    {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (D : FragmentReadout M G H O) (future : KrausChannel M) (sigma : Density M)
    (hin : ∀ x, C.domain (stage0Conditional U hU sigma x).matrix)
    (hp : Persists D future C.domain C.times) (n : ℕ) (hn : n ∈ C.times) (x : Path) (o : O) :
    D.probability ((krausMap future.operator)^[n] (nativeBlocks A schedule sigma x)) o =
      D.probability (stage0Conditional U hU sigma x).matrix o :=
  external_fixed_readout A schedule U hU sigma (hr.conditional sigma) D future
    C.domain C.times hin hp n hn x o

/-- Every actual original M with card>=2, arbitrary whole-M four-unitary U.
S and its square law are derived BEFORE the physical-model availability inputs.
The selected external code/matrices may be narrower than all local unitaries;
only actual scheduled lab/matrix equality, declaration membership and admission
are required. All preparations and all subsets use this ONE derived schedule. -/
theorem exists_external_tier3_adapter (hM : 2 ≤ Fintype.card M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (C : Convention M F O) :
    ∃ (S : CMatrix M M) (hS : IsEncoding S),
      S*S = ArbitraryBranchNativeSynthesis.residual U ∧
      ∀ {ExternalCode : Type d} [DecidableEq ExternalCode]
        (B : NativeAlphabet ExternalCode M)
        (f : ArbitraryNativeBridge.Code WeylNativeCnot.Code → ExternalCode)
        (declared : Finset ExternalCode)
        (admitted : Lab → CMatrix (Qubit × M) (Qubit × M) → Prop),
        (∀ c ∈ ArbitraryNativeBridge.finiteSchedule M,
          B.lab (f c) = (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS).lab c) →
        (∀ c ∈ ArbitraryNativeBridge.finiteSchedule M,
          B.operation (f c) = (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS).operation c) →
        ScheduledAdmission B ((ArbitraryNativeBridge.finiteSchedule M).map f) declared admitted →
        (∀ c ∈ (ArbitraryNativeBridge.finiteSchedule M).map f,
          c ∈ declared ∧ admitted (B.lab c) (B.operation c) ∧
          IsEncoding (globalOperation B c) ∧
          (globalOperation B c = ((1 : CMatrix Qubit Qubit) ⊗ₖ B.operation c).submatrix agLayout agLayout ∨
           globalOperation B c = ((1 : CMatrix Qubit Qubit) ⊗ₖ B.operation c).submatrix bgLayout bgLayout)) ∧
        Returns B ((ArbitraryNativeBridge.finiteSchedule M).map f) U hU C := by
  obtain ⟨S,hS,hSq⟩ := UnitarySquareRoot.exists_unitary_sqrt
    (ArbitraryBranchNativeSynthesis.residual U) (ArbitraryBranchNativeSynthesis.residual_valid U hU)
  refine ⟨S,hS,hSq,?_⟩
  intro ExternalCode inst B f declared admitted hl ho ha
  refine ⟨scheduled_local_unitary_admitted B _ declared admitted ha, ?_⟩
  apply returns_of_circuit
  rw [mapped_circuit (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS) B f
    (ArbitraryNativeBridge.finiteSchedule M) hl ho]
  exact ArbitraryNativeBridge.circuit_dictionary _ _
    (ArbitraryNativeBridge.finiteBridge_dictionary hM) U hU S hS hSq

/-- Exact positive scalar branch on the SAME M. residual=I is an independent
branch-table condition, not a target channel/circuit-return assumption. The
lemma even holds outside singleton M, whenever this condition happens to hold. -/
theorem singleton_positive_adapter
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U = 1) (C : Convention M F O)
    {ExternalCode : Type d} [DecidableEq ExternalCode]
    (B : NativeAlphabet ExternalCode M) (f : Qubit → ExternalCode)
    (declared : Finset ExternalCode)
    (admitted : Lab → CMatrix (Qubit × M) (Qubit × M) → Prop)
    (hl : ∀ c ∈ SingletonCarrierCriterion.twoSchedule,
      B.lab (f c) = (SingletonCarrierCriterion.twoAlphabet U hU).lab c)
    (ho : ∀ c ∈ SingletonCarrierCriterion.twoSchedule,
      B.operation (f c) = (SingletonCarrierCriterion.twoAlphabet U hU).operation c)
    (ha : ScheduledAdmission B (SingletonCarrierCriterion.twoSchedule.map f) declared admitted) :
    (∀ c ∈ SingletonCarrierCriterion.twoSchedule.map f,
      c ∈ declared ∧ admitted (B.lab c) (B.operation c) ∧
      IsEncoding (globalOperation B c) ∧
      (globalOperation B c = ((1 : CMatrix Qubit Qubit) ⊗ₖ B.operation c).submatrix agLayout agLayout ∨
       globalOperation B c = ((1 : CMatrix Qubit Qubit) ⊗ₖ B.operation c).submatrix bgLayout bgLayout)) ∧
    Returns B (SingletonCarrierCriterion.twoSchedule.map f) U hU C := by
  refine ⟨scheduled_local_unitary_admitted B _ declared admitted ha, ?_⟩
  apply returns_of_circuit
  rw [mapped_circuit (SingletonCarrierCriterion.twoAlphabet U hU) B f
    SingletonCarrierCriterion.twoSchedule hl ho]
  exact SingletonCarrierCriterion.two_circuit_dictionary U hU hr

/-- Every actual singleton M, ANY actual alphabet/schedule (including arbitrary
path mixing): a nontrivial residual cannot return even the plus-product channel.
Adding admission premises cannot evade this obstruction. -/
theorem singleton_negative_control (hM : Fintype.card M = 1)
    {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code) (sigma : Density M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U ≠ 1) :
    ((nativeState A schedule (Classification.productInput.tensor sigma)).marginalRight).matrix ≠
      (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix := by
  intro hreturn
  exact hr (SingletonCarrierCriterion.native_plus_return_forces_residual_one
    hM A schedule sigma U hU hreturn)

/-- A physical density excludes the empty algebraic mediator carrier. -/
theorem density_card_positive (sigma : Density M) : 0 < Fintype.card M := by
  by_contra hn
  have hz : Fintype.card M = 0 := by omega
  letI : IsEmpty M := Fintype.card_eq_zero_iff.mp hz
  have ht : Matrix.trace sigma.matrix = 0 :=
    Matrix.trace_eq_zero_of_isEmpty sigma.matrix
  have he : (0 : ℂ) = 1 := ht.symm.trans sigma.trace_one
  exact zero_ne_one he

/-- Exact dimension split; the singleton branch is admitted precisely at the
accepted residual criterion. No universal singleton synthesis is asserted. -/
theorem physical_carrier_cases (sigma : Density M) :
    Fintype.card M = 1 ∨ 2 ≤ Fintype.card M := by
  have hp := density_card_positive sigma
  omega

/-- Exact same Fin4 target of the accepted Gaussian-rational experiment:
I,P01,P12,-P02. These permutations couple the chosen qubit/rest coordinates;
the universal theorem has no local-factor hypothesis on U. -/
def coupledTable (x : Path) : CMatrix (Fin 4) (Fin 4) :=
  if x = (0,0) then 1 else
  if x = (0,1) then NativeFullPreparationRecord.perm (Equiv.swap 0 1) else
  if x = (1,0) then NativeFullPreparationRecord.perm (Equiv.swap 1 2) else
  -NativeFullPreparationRecord.perm (Equiv.swap 0 2)

theorem coupledTable_valid (x : Path) : IsEncoding (coupledTable x) := by
  unfold coupledTable
  split_ifs
  · change (1 : CMatrix (Fin 4) (Fin 4))ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact NativeFullPreparationRecord.perm_valid _
  · exact NativeFullPreparationRecord.perm_valid _
  · change (-NativeFullPreparationRecord.perm (Equiv.swap 0 2))ᴴ *
      (-NativeFullPreparationRecord.perm (Equiv.swap 0 2)) = 1
    rw [Matrix.conjTranspose_neg, neg_mul_neg]
    exact NativeFullPreparationRecord.perm_valid (Equiv.swap (0 : Fin 4) 2)

local instance : DecidableEq (ArbitraryNativeBridge.Code WeylNativeCnot.Code) := Classical.decEq _

/-- A concrete nonfactorized target is consumed on the actual original Fin4.
The fragment/task/time conventions are whatever this SAME model declares.
Admission remains per actual code in its derived schedule, not universal. -/
theorem coupled_fin4_adapter (C : Convention (Fin 4) F O) :
    ∃ (S : CMatrix (Fin 4) (Fin 4)) (hS : IsEncoding S),
      S*S = ArbitraryBranchNativeSynthesis.residual coupledTable ∧
      ∀ (declared : Finset (ArbitraryNativeBridge.Code WeylNativeCnot.Code))
        (admitted : Lab → CMatrix (Qubit × Fin 4) (Qubit × Fin 4) → Prop),
        ScheduledAdmission
          (ArbitraryNativeBridge.finiteAlphabet (by decide : 2 ≤ Fintype.card (Fin 4))
            coupledTable coupledTable_valid S hS)
          (ArbitraryNativeBridge.finiteSchedule (Fin 4)) declared admitted →
        Returns
          (ArbitraryNativeBridge.finiteAlphabet (by decide : 2 ≤ Fintype.card (Fin 4))
            coupledTable coupledTable_valid S hS)
          (ArbitraryNativeBridge.finiteSchedule (Fin 4)) coupledTable coupledTable_valid C := by
  obtain ⟨S,hS,hSq⟩ := UnitarySquareRoot.exists_unitary_sqrt
    (ArbitraryBranchNativeSynthesis.residual coupledTable)
    (ArbitraryBranchNativeSynthesis.residual_valid coupledTable coupledTable_valid)
  refine ⟨S,hS,hSq,?_⟩
  intro declared admitted ha
  apply returns_of_circuit
  exact ArbitraryNativeBridge.circuit_dictionary _ _
    (ArbitraryNativeBridge.finiteBridge_dictionary (by decide : 2 ≤ Fintype.card (Fin 4)))
    coupledTable coupledTable_valid S hS hSq

/-- Initial separability/product is available independently of all synthesis. -/
theorem admissible_initial_product (alpha beta : Density Qubit) (sigma : Density M) :
    Classification.SeparableMatrix (alpha.tensor beta).matrix ∧
      ((alpha.tensor beta).tensor sigma).matrix = (alpha.tensor beta).matrix ⊗ₖ sigma.matrix :=
  initial_product alpha beta sigma

end SixBirdsQGGR.Mediation.Tier3AdmissionAdapter

#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.scheduled_local_unitary_admitted
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.mapped_circuit
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.returns_of_circuit
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.same_whole_POVM
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.fixed_readout_persistence
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.exists_external_tier3_adapter
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.singleton_positive_adapter
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.singleton_negative_control
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.density_card_positive
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.physical_carrier_cases
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.coupledTable_valid
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.coupled_fin4_adapter
#print axioms SixBirdsQGGR.Mediation.Tier3AdmissionAdapter.admissible_initial_product
end
