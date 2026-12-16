import SixBirdsQGGR.Mediation.SameGramRedundantRecords
import SixBirdsQGGR.Mediation.FullTier3RecordTransport
import Mathlib.Logic.Equiv.Fin.Basic

/-! P2853 UNEXECUTED SOURCE. Instantiate the existing dim16 SAME-M copy
record circuit with all nonempty fragment subsets, an explicit uniform
four-label loss, zero tolerance, identity access and identity future time.
The score and maximal disjoint redundancy are derived, not input fields.
The authentic mixed-Pauli comparison has a DIFFERENT qubit mediator.
No optimized pointer-algebra, physical-stability, GPT or full-D2 claim. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.ConcreteTier3Records
open FixedMediatorWords ProcessEmbedding FullTier3RecordTransport

abbrev M := P2606.Mediator
abbrev Factors (_ : Fin 2) := Path
abbrev SubsetCarrier (s : Finset (Fin 2)) := FullTier3RecordTransport.Fragment Factors s

def lab (c : Fin 2) : Lab := if c=0 then .a else .b
def operation (c : Fin 2) : CMatrix (Qubit × M) (Qubit × M) :=
  if c=0 then ControlledSchur.controlled P2606.aControl
  else ControlledSchur.controlled P2606.bControl

theorem operation_valid (c : Fin 2) : IsEncoding (operation c) := by
  fin_cases c
  · exact ControlledSchur.controlled_isometry _ P2606.aControl_valid
  · exact ControlledSchur.controlled_isometry _ P2606.bControl_valid

def alphabet : NativeAlphabet (Fin 2) M := ⟨lab,operation,operation_valid⟩
def schedule : List (Fin 2) := [0,1]

theorem circuit_word : circuit alphabet schedule = wordMatrix P2606.copyWord := rfl

theorem primitive_local (c : Fin 2) :
    globalOperation alphabet c = ((1 : CMatrix Qubit Qubit) ⊗ₖ operation c).submatrix agLayout agLayout ∨
    globalOperation alphabet c = ((1 : CMatrix Qubit Qubit) ⊗ₖ operation c).submatrix bgLayout bgLayout :=
  globalOperation_local alphabet c

theorem all_complex_channel (R : CMatrix Path Path) :
    partialTraceRight (circuit alphabet schedule * (R ⊗ₖ P2606.environment.matrix) *
      (circuit alphabet schedule)ᴴ) = Classification.dephase R := by
  rw [circuit_word]
  exact P2606.all_matrix_dephasing R

def recordStates : Path → CMatrix M M := nativeBlocks alphabet schedule P2606.environment

theorem native_conditional (x : Path) : recordStates x = (P2606.conditionalState x).matrix := by
  have h := conditional_return P2606.copyWord P2606.copyWord_legal P2606.environment x
  rw [run_matrix] at h
  change pathBlock (circuit alphabet schedule *
    ((pathDensity x).matrix ⊗ₖ P2606.environment.matrix) * (circuit alphabet schedule)ᴴ) x = _
  rw [circuit_word]
  exact h

theorem native_basis (x : Path) : recordStates x = (Density.basis (x,x)).matrix :=
  (native_conditional x).trans (P2606.conditionalState_basis x)

def coordinates : M ≃ (Fin 2 → Path) := (finTwoArrowEquiv Path).symm

theorem coordinates_duplicate (x : Path) : coordinates (x,x) = fun _ => x := by
  funext k
  fin_cases k <;> rfl

theorem subset_coordinates_duplicate (s : Finset (Fin 2)) (x : Path) :
    subsetLayout coordinates s (x,x) =
      ((fun _ : {k : Fin 2 // k ∈ s} => x), (fun _ : {k : Fin 2 // k ∉ s} => x)) := by
  rw [subsetLayout_apply, coordinates_duplicate]

section Basis
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem basis_reindex (e : A ≃ B) (a : A) :
    (Density.basis a).matrix.submatrix e.symm e.symm = (Density.basis (e a)).matrix := by
  rw [Density.basis_matrix, Density.basis_matrix]
  simpa only [Equiv.symm_symm] using Matrix.submatrix_single_equiv e.symm e.symm a a (1 : ℂ)

theorem basis_tensor (a : A) (b : B) :
    (Density.basis (a,b)).matrix = (Density.basis a).matrix ⊗ₖ (Density.basis b).matrix := by
  rw [Density.basis_matrix, Density.basis_matrix, Density.basis_matrix,
    Matrix.single_kronecker_single, one_mul]

theorem trace_tensor (T : CMatrix A A) (S : CMatrix B B) :
    partialTraceRight (T ⊗ₖ S) = Matrix.trace S • T := by
  ext i j
  change (∑ b, T i j*S b b) = Matrix.trace S*T i j
  rw [← Finset.mul_sum]
  exact mul_comm _ _

theorem basis_marginal (a : A) (b : B) :
    partialTraceRight (Density.basis (a,b)).matrix = (Density.basis a).matrix := by
  rw [basis_tensor, trace_tensor, Density.trace_one, one_smul]
end Basis

def identityChannel (A : Type*) [Fintype A] [DecidableEq A] : KrausChannel A where
  count := 1
  operator := fun _ => 1
  complete := by
    simp only [Fin.sum_univ_one, Matrix.conjTranspose_one, Matrix.one_mul]

theorem identity_map {A : Type*} [Fintype A] [DecidableEq A] (S : CMatrix A A) :
    krausMap (identityChannel A).operator S = S := by
  change (∑ _ : Fin 1, (1 : CMatrix A A)*S*(1 : CMatrix A A)ᴴ) = S
  simp only [Fin.sum_univ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- For nonempty s, read an actual contained coordinate. The empty subset
has a legal constant-label fallback and is excluded by eligibility. -/
def readLabel (s : Finset (Fin 2)) (m : SubsetCarrier s) : Path :=
  if hs : s.Nonempty then m ⟨hs.choose,hs.choose_spec⟩ else (0,0)

def effect (s : Finset (Fin 2)) (o : Path) : CMatrix (SubsetCarrier s) (SubsetCarrier s) :=
  Matrix.diagonal (fun m => if readLabel s m=o then 1 else 0)

theorem effect_legal (s : Finset (Fin 2)) : Classification.LegalPOVM (effect s) := by
  refine ⟨?_,?_⟩
  · intro o
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro m
    split_ifs <;> positivity
  · ext m n
    by_cases hmn : m=n
    · subst n
      simp [effect, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply, eq_comm]
    · simp [effect, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply, hmn]

theorem readLabel_constant (s : Finset (Fin 2)) (hs : s.Nonempty) (x : Path) :
    readLabel s (fun _ => x) = x := by
  simp only [readLabel, dif_pos hs]

theorem effect_born_basis (s : Finset (Fin 2)) (m : SubsetCarrier s) (o : Path) :
    (Matrix.trace (effect s o * (Density.basis m).matrix)).re =
      if o=readLabel s m then 1 else 0 := by
  rw [Matrix.trace_mul_comm, Density.basis_matrix, Matrix.trace_single_mul, one_smul]
  simp only [effect, Matrix.diagonal_apply_eq]
  change (if readLabel s m=o then (1 : ℂ) else 0).re = _
  by_cases h : o=readLabel s m <;> simp [h, eq_comm]

def readouts : Readouts M Factors Path :=
  readoutFamily coordinates (fun _ s => identityChannel (SubsetCarrier s))
    (fun _ s => effect s) (fun _ s => effect_legal s)

def future (_ : ℕ) : KrausChannel M := identityChannel M

theorem accessed_matrix (n : ℕ) (s : Finset (Fin 2)) (S : CMatrix M M) :
    accessMatrix (readouts n s) S =
      partialTraceRight (S.submatrix (subsetLayout coordinates s).symm (subsetLayout coordinates s).symm) := by
  change krausMap (identityChannel (SubsetCarrier s)).operator
    (partialTraceRight (S.submatrix (subsetLayout coordinates s).symm (subsetLayout coordinates s).symm)) = _
  exact identity_map _

theorem full_subset_observations (n : ℕ) (s : Finset (Fin 2)) (x : Path) :
    observations readouts future recordStates n s x = (Density.basis (fun _ : {k : Fin 2 // k ∈ s} => x)).matrix := by
  change accessMatrix (readouts n s) (krausMap (identityChannel M).operator (recordStates x)) = _
  rw [identity_map, accessed_matrix, native_basis,
    basis_reindex, subset_coordinates_duplicate, basis_marginal]

theorem probability_born (n : ℕ) (s : Finset (Fin 2)) (x o : Path) :
    probabilityTable readouts future recordStates n s x o =
      Classification.born ((readouts n s).accessState ((future n).apply (P2606.conditionalState x)))
        ((readouts n s).effect o) := by
  change (readouts n s).probability (krausMap (future n).operator (recordStates x)) o = _
  rw [native_conditional]
  rfl

theorem full_subset_born (n : ℕ) (s : Finset (Fin 2)) (hs : s.Nonempty) (x o : Path) :
    probabilityTable readouts future recordStates n s x o = if o=x then 1 else 0 := by
  change (Matrix.trace (effect s o * observations readouts future recordStates n s x)).re = _
  rw [full_subset_observations, effect_born_basis, readLabel_constant s hs]

def prior (_ : Path) : ℝ := 1/4

theorem prior_nonnegative (x : Path) : 0 ≤ prior x := by norm_num [prior]
theorem prior_normalized : (∑ x : Path, prior x) = 1 := by
  norm_num [prior, Fintype.sum_prod_type, Fin.sum_univ_two]

def loss (_ : ℕ) : Loss Factors := fun s states => averageLabelError prior id (effect s) states

theorem full_subset_loss_zero (n : ℕ) (s : Finset (Fin 2)) (hs : s.Nonempty) :
    loss n s (observations readouts future recordStates n s) = 0 := by
  change (∑ x : Path, prior x*(1-(Matrix.trace
    (effect s x * observations readouts future recordStates n s x)).re)) = 0
  apply Finset.sum_eq_zero
  intro x _hx
  have hp := full_subset_born n s hs x x
  change (Matrix.trace (effect s x * observations readouts future recordStates n s x)).re =
    (if x=x then (1 : ℝ) else 0) at hp
  rw [hp, if_pos rfl, sub_self, mul_zero]

def eligible : Finset (Finset (Fin 2)) := (Finset.univ : Finset (Fin 2)).powerset.erase ∅

theorem eligible_coverage (s : Finset (Fin 2)) : s ∈ eligible ↔ s.Nonempty := by
  simp [eligible, Finset.nonempty_iff_ne_empty]

theorem eligible_card : eligible.card = 3 := by decide

/-- This finite universal bound covers EVERY nonempty disjoint subset
packing on Fin2, including any packing using the full two-coordinate set. -/
theorem disjoint_packing_bound : ∀ packing : Finset (Finset (Fin 2)),
    (↑packing : Set (Finset (Fin 2))).Pairwise (fun s t => Disjoint s t) →
    (∀ s ∈ packing, s.Nonempty) → packing.card ≤ 2 := by
  intro packing hp hn
  let pick : packing → Fin 2 := fun s => (hn s.val s.property).choose
  have hmem (s : packing) : pick s ∈ s.val := (hn s.val s.property).choose_spec
  have hi : Function.Injective pick := by
    intro s t he
    apply Subtype.ext
    by_contra hst
    have hd : Disjoint s.val t.val := hp s.property t.property hst
    have ht : pick s ∈ t.val := he.symm ▸ hmem t
    exact (Finset.disjoint_left.mp hd (hmem s)) ht
  have hc := Fintype.card_le_of_injective pick hi
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

def twoRecords : Finset (Finset (Fin 2)) := {{0},{1}}

theorem twoRecords_card : twoRecords.card = 2 := by decide

theorem twoRecords_candidate (n : ℕ) :
    twoRecords ∈ packingCandidates eligible
      (Recoverable (loss n) (observations readouts future recordStates n) 0) := by
  delta FullTier3RecordTransport.packingCandidates
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨by decide, by decide, ?_⟩
  intro s hs
  have hn : s.Nonempty := (eligible_coverage s).mp ((show twoRecords ⊆ eligible by decide) hs)
  refine ⟨hn,?_⟩
  change loss n s (observations readouts future recordStates n s) ≤ 0
  exact (full_subset_loss_zero n s hn).le

theorem redundancy_two (n : ℕ) :
    redundancy eligible (Recoverable (loss n) (observations readouts future recordStates n) 0) = 2 := by
  apply Nat.le_antisymm
  · obtain ⟨packing,hp,he⟩ := redundancy_attained eligible
      (Recoverable (loss n) (observations readouts future recordStates n) 0)
    rw [he]
    have hg := (Finset.mem_filter.mp hp).2
    exact disjoint_packing_bound packing hg.1 (fun s hs => (hg.2 s hs).1)
  · have h := packing_card_le eligible
      (Recoverable (loss n) (observations readouts future recordStates n) 0) twoRecords (twoRecords_candidate n)
    rw [twoRecords_card] at h
    exact h

/-- Identity future and time-independent access/effects preserve the full
accessed family for ANY states, not merely the desired record states. -/
theorem observations_stationary (states : Path → CMatrix M M) (n : ℕ) :
    observations readouts future states n = baselineObservations readouts states := by
  funext s x
  change accessMatrix (readouts n s) (krausMap (identityChannel M).operator (states x)) =
    accessMatrix (readouts 0 s) (states x)
  rw [identity_map]
  rfl

theorem identity_score_persistence (times : Finset ℕ) :
    ScorePersists readouts future loss eligible (fun _ => True) times := by
  intro n _hn states _hin s _hs
  change averageLabelError prior id (effect s) (observations readouts future states n s) =
    averageLabelError prior id (effect s) (baselineObservations readouts states s)
  rw [observations_stationary states n]

theorem concrete_record_instance (n : ℕ) :
    circuit alphabet schedule = wordMatrix P2606.copyWord ∧
    (∀ s ∈ eligible, loss n s (observations readouts future recordStates n s) = 0) ∧
    redundancy eligible (Recoverable (loss n) (observations readouts future recordStates n) 0) = 2 :=
  ⟨circuit_word,fun s hs => full_subset_loss_zero n s ((eligible_coverage s).mp hs),redundancy_two n⟩

/-- A normalized uniform four-label task on identical states has error3/4
for every legal POVM. This declares the metric rather than a binary proxy. -/
theorem identical_state_error {A : Type*} [Fintype A] [DecidableEq A]
    (tau : Density A) (E : Path → CMatrix A A) (hE : Classification.LegalPOVM E) :
    averageLabelError prior id E (fun _ => tau.matrix) = 3/4 := by
  have ht := Classification.born_total tau E hE
  change (∑ x : Path, (Matrix.trace (E x*tau.matrix)).re) = 1 at ht
  change (∑ x : Path, (1/4 : ℝ)*(1-(Matrix.trace (E x*tau.matrix)).re)) = 3/4
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at ht ⊢
  linarith

theorem equal_conditionals_error {A : Type*} [Fintype A] [DecidableEq A]
    (states : Path → CMatrix A A) (tau : Density A) (hs : ∀ x, states x=tau.matrix)
    (E : Path → CMatrix A A) (hE : Classification.LegalPOVM E) :
    averageLabelError prior id E states = 3/4 := by
  have he : states=(fun _ : Path => tau.matrix) := funext hs
  rw [he]
  exact identical_state_error tau E hE

/-- Authentic comparison on DIFFERENT mediator M=Fin2, initial I2/2;
the dim16 record carrier is not identified with this qubit carrier. -/
theorem mixed_pauli_four_label_error (E : Path → CMatrix Qubit Qubit)
    (hE : Classification.LegalPOVM E) :
    averageLabelError prior id E (fun x => (Classification.pauliConditional x).matrix) = 3/4 := by
  exact equal_conditionals_error _ Classification.mixedEnvironment
    Classification.pauliConditional_matrix E hE

end SixBirdsQGGR.Mediation.ConcreteTier3Records

#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.operation_valid
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.circuit_word
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.primitive_local
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.all_complex_channel
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.native_conditional
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.native_basis
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.subset_coordinates_duplicate
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.effect_legal
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.full_subset_observations
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.probability_born
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.full_subset_born
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.prior_normalized
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.full_subset_loss_zero
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.eligible_coverage
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.eligible_card
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.disjoint_packing_bound
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.twoRecords_candidate
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.redundancy_two
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.observations_stationary
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.identity_score_persistence
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.concrete_record_instance
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.identical_state_error
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.equal_conditionals_error
#print axioms SixBirdsQGGR.Mediation.ConcreteTier3Records.mixed_pauli_four_label_error
end
