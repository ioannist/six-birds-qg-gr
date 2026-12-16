import SixBirdsQGGR.Verdict.CoherentJournal.QuantumSixStatePopulation

/-! The actual terminal, its reverse, and the native geometry split on the
same six-state source. All commands are original local letters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1500
open scoped Matrix Kronecker ComplexOrder Classical BigOperators

namespace SixBirdsQGGR.Verdict.QuantumSixStateTerminal
open Mediation FixedMediatorWords ProcessEmbedding
open NativeFullPreparationRecord (perm perm_entry perm_adjoint perm_mul perm_valid pathCnot reverseCnot)
open ArbitraryBranchNativeSynthesis
  (localPermutation spectatorPermutation spectator_matrix amPermutation mbPermutation abPermutation
    bridge_permutation)
open QuantumSixStatePopulation
  (M layout source source_exact source_original_weights matter population givens receiver busFlip)

inductive CnotLetter
  | am | mb | bm
  deriving DecidableEq

abbrev Letter := QuantumSixStatePopulation.Letter ⊕ CnotLetter
abbrev Joint := Whole M

private def cnotLab : CnotLetter → Lab
  | .am => .a
  | .mb | .bm => .b

private def cnotLocal : CnotLetter → Equiv.Perm (Qubit × M)
  | .am | .bm => localPermutation layout pathCnot
  | .mb => localPermutation layout reverseCnot

/-- The part of the original alphabet used by the terminal, reverse, and suffix. -/
def alphabet : NativeAlphabet Letter M where
  lab := Sum.elim QuantumSixStatePopulation.alphabet.lab cnotLab
  operation := Sum.elim QuantumSixStatePopulation.alphabet.operation (fun c => perm (cnotLocal c))
  unitary
    | .inl c => QuantumSixStatePopulation.alphabet.unitary c
    | .inr c => perm_valid (cnotLocal c)

def bmPermutation : Equiv.Perm Joint :=
  spectatorPermutation bgLayout (localPermutation layout pathCnot)

private def cnotGlobal : CnotLetter → Equiv.Perm Joint
  | .am => amPermutation layout
  | .mb => mbPermutation layout
  | .bm => bmPermutation

private theorem global_cnot (c : CnotLetter) :
    globalOperation alphabet (.inr c) = perm (cnotGlobal c) := by
  cases c
  · exact spectator_matrix agLayout (localPermutation layout pathCnot)
  · exact spectator_matrix bgLayout (localPermutation layout reverseCnot)
  · exact spectator_matrix bgLayout (localPermutation layout pathCnot)

private theorem global_suffix_letter (c : QuantumSixStatePopulation.Letter) :
    globalOperation alphabet (.inl c) =
      globalOperation QuantumSixStatePopulation.alphabet c := rfl

private theorem global_receiver :
    globalOperation alphabet (.inl .receiver) = (1 : CMatrix Path Path) ⊗ₖ receiver :=
  QuantumSixStatePopulation.global_receiver

private theorem global_receiver_adjoint :
    globalOperation alphabet (.inl .receiverInverse) =
      (globalOperation alphabet (.inl .receiver))ᴴ := by
  rw [global_receiver, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact QuantumSixStatePopulation.global_receiver_inverse

private theorem cnot_involution (c : CnotLetter) (i : Joint) :
    cnotGlobal c (cnotGlobal c i) = i := by
  obtain ⟨⟨a,b⟩,m⟩ := i
  cases c <;> fin_cases a <;> fin_cases b <;> fin_cases m <;> decide

private theorem cnot_symm (c : CnotLetter) : (cnotGlobal c).symm = cnotGlobal c := by
  apply Equiv.ext
  intro i
  apply (cnotGlobal c).injective
  rw [Equiv.apply_symm_apply, cnot_involution]

private theorem global_cnot_adjoint (c : CnotLetter) :
    (globalOperation alphabet (.inr c))ᴴ = globalOperation alphabet (.inr c) := by
  rw [global_cnot, perm_adjoint, cnot_symm]

/-- Chronological order, with four actual local gates for the borrowed-bit AB operation. -/
def terminalWord : List Letter :=
  [.inr .bm, .inr .am, .inr .mb, .inr .am, .inr .mb, .inl .receiver]

def reverseWord : List Letter :=
  [.inl .receiverInverse, .inr .mb, .inr .am, .inr .mb, .inr .am, .inr .bm]

def suffixWord : List Letter := QuantumSixStatePopulation.suffix.map Sum.inl

def continuation : List Letter := reverseWord ++ suffixWord

def prefixPermutation : Equiv.Perm Joint := abPermutation * bmPermutation

theorem terminal_return :
    circuit alphabet terminalWord = ((1 : CMatrix Path Path) ⊗ₖ receiver) * perm prefixPermutation := by
  have bridge :
      perm (mbPermutation layout) * perm (amPermutation layout) *
        perm (mbPermutation layout) * perm (amPermutation layout) = perm (abPermutation (M := M)) := by
    simp only [perm_mul, bridge_permutation]
  simp only [terminalWord, circuit, Matrix.one_mul, global_receiver, global_cnot, cnotGlobal]
  rw [Matrix.mul_assoc ((1 : CMatrix Path Path) ⊗ₖ receiver),
    Matrix.mul_assoc ((1 : CMatrix Path Path) ⊗ₖ receiver),
    Matrix.mul_assoc ((1 : CMatrix Path Path) ⊗ₖ receiver),
    Matrix.mul_assoc ((1 : CMatrix Path Path) ⊗ₖ receiver), bridge, prefixPermutation, perm_mul]

theorem reverse_return : circuit alphabet reverseWord = (circuit alphabet terminalWord)ᴴ := by
  simp only [reverseWord, terminalWord, circuit, Matrix.one_mul, Matrix.conjTranspose_mul,
    global_cnot_adjoint, global_receiver_adjoint, Matrix.mul_assoc]

private theorem circuit_append (s t : List Letter) :
    circuit alphabet (s ++ t) = circuit alphabet t * circuit alphabet s := by
  induction s with
  | nil => simp [circuit]
  | cons c s step => simp only [List.cons_append, circuit, step, Matrix.mul_assoc]

private theorem circuit_suffix_map (s : List QuantumSixStatePopulation.Letter) :
    circuit alphabet (s.map Sum.inl) = circuit QuantumSixStatePopulation.alphabet s := by
  induction s with
  | nil => rfl
  | cons c s step => simp only [List.map_cons, circuit, step, global_suffix_letter]

theorem actual_undo_continuation :
    circuit alphabet (terminalWord ++ continuation) =
      circuit QuantumSixStatePopulation.alphabet QuantumSixStatePopulation.suffix := by
  rw [continuation, circuit_append, circuit_append, reverse_return, Matrix.mul_assoc,
    show (circuit alphabet terminalWord)ᴴ * circuit alphabet terminalWord = 1 from
      circuit_valid alphabet terminalWord, Matrix.mul_one, suffixWord, circuit_suffix_map]

/-- The sign of the actual reached order coordinate, on the original order/bus basis. -/
def outputSignValue (m : M) : ℂ := if m.val < 3 then 1 else -1

/-- The source sign (Z_c\otimes\mathrm{diag}(1,-1,1)) on the same basis. -/
def sourceSignValue (m : M) : ℂ := if m.val % 2 = 0 then 1 else -1

def bSignValue (b : Qubit) : ℂ := if b = 0 then 1 else -1

def outputSign : CMatrix Joint Joint := Matrix.diagonal (fun i => outputSignValue i.2)
def sourceSign : CMatrix M M := Matrix.diagonal sourceSignValue
def matterSign : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal bSignValue
def inputSign : CMatrix Joint Joint := matterSign ⊗ₖ sourceSign

theorem output_sign_actual_order (m : M) :
    outputSignValue m = if (layout m).1 = 0 then 1 else -1 := by
  fin_cases m <;>
    simp (config := { decide := true }) only [outputSignValue, if_true, if_false]

private theorem one_tensor_diagonal {A V : Type*} [DecidableEq A] [DecidableEq V]
    (f : V → ℂ) :
    (1 : CMatrix A A) ⊗ₖ Matrix.diagonal f = Matrix.diagonal (fun i : A × V => f i.2) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp only [one_mul]

theorem input_sign_diagonal :
    inputSign = Matrix.diagonal (fun i : Joint => bSignValue i.1.2 * sourceSignValue i.2) := by
  rw [inputSign, matterSign, one_tensor_diagonal, sourceSign, Matrix.diagonal_kronecker_diagonal]

private theorem givens_preserves_order :
    Matrix.diagonal outputSignValue * givens = givens * Matrix.diagonal outputSignValue := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) only [outputSignValue, givens, if_true, if_false] <;> simp

private theorem bus_transports_sign :
    Matrix.diagonal outputSignValue * perm busFlip = perm busFlip * sourceSign := by
  ext i j
  rw [sourceSign, Matrix.diagonal_mul, Matrix.mul_diagonal, perm_entry]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) only [outputSignValue, sourceSignValue, if_true, if_false] <;>
    simp

private theorem receiver_transports_sign :
    outputSign * ((1 : CMatrix Path Path) ⊗ₖ receiver) =
      ((1 : CMatrix Path Path) ⊗ₖ receiver) * ((1 : CMatrix Path Path) ⊗ₖ sourceSign) := by
  rw [outputSign, ← one_tensor_diagonal, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    receiver, ← Matrix.mul_assoc (Matrix.diagonal outputSignValue), givens_preserves_order,
    Matrix.mul_assoc givens, bus_transports_sign, ← Matrix.mul_assoc givens]

private theorem prefix_sign (i : Joint) :
    sourceSignValue ((prefixPermutation i).2) =
      bSignValue i.1.2 * sourceSignValue i.2 := by
  obtain ⟨⟨a,b⟩,m⟩ := i
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    simp (config := { decide := true }) only [sourceSignValue, bSignValue, if_true, if_false] <;> simp

private theorem prefix_transports_sign :
    ((1 : CMatrix Path Path) ⊗ₖ sourceSign) * perm prefixPermutation =
      perm prefixPermutation * inputSign := by
  rw [sourceSign, one_tensor_diagonal, input_sign_diagonal]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, perm_entry]
  by_cases h : i = prefixPermutation j
  · subst i
    simp [prefix_sign]
  · simp only [if_neg h, mul_zero, zero_mul]

theorem terminal_sign_transport :
    outputSign * circuit alphabet terminalWord = circuit alphabet terminalWord * inputSign := by
  rw [terminal_return, ← Matrix.mul_assoc, receiver_transports_sign, Matrix.mul_assoc,
    prefix_transports_sign, ← Matrix.mul_assoc]

private theorem b_sign_matter :
    matterSign * matter.matrix * matterSign = matter.matrix := by
  let l : Density Qubit :=
    Density.mix (49/50) (by norm_num) (by norm_num)
      Classification.plusDensity Classification.mixedEnvironment
  let r : Density Qubit :=
    Density.mix (99/100) (by norm_num) (by norm_num) (Density.basis 0) (Density.basis 1)
  change ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal bSignValue) *
      (l.matrix ⊗ₖ r.matrix) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal bSignValue) =
    l.matrix ⊗ₖ r.matrix
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [bSignValue, r, Density.mix, Density.basis_matrix, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, Complex.real_smul, smul_eq_mul]

theorem source_sign_exchange : sourceSign * (source true).matrix * sourceSign =
    (source false).matrix := by
  rw [source_exact, source_exact]
  ext i j
  rw [sourceSign, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) only [sourceSignValue, if_true, if_false, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul] <;>
    norm_num

private theorem input_sign_exchange :
    inputSign * (matter.tensor (source true)).matrix * inputSign =
      (matter.tensor (source false)).matrix := by
  change (matterSign ⊗ₖ sourceSign) * (matter.matrix ⊗ₖ (source true).matrix) *
      (matterSign ⊗ₖ sourceSign) = matter.matrix ⊗ₖ (source false).matrix
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, b_sign_matter, source_sign_exchange]

private theorem output_sign_adjoint : outputSignᴴ = outputSign := by
  ext i j
  rw [Matrix.conjTranspose_apply, outputSign, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    by_cases hc : i.2.val < 3 <;> simp [outputSignValue, hc]
  · simp [h, Ne.symm h]

private theorem input_sign_adjoint : inputSignᴴ = inputSign := by
  rw [input_sign_diagonal]
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    by_cases hb : i.1.2 = 0 <;> by_cases hm : i.2.val % 2 = 0 <;>
      simp [bSignValue, sourceSignValue, hb, hm]
  · simp [h, Ne.symm h]

private theorem terminal_adjoint_sign_transport :
    (circuit alphabet terminalWord)ᴴ * outputSign =
      inputSign * (circuit alphabet terminalWord)ᴴ := by
  simpa only [Matrix.conjTranspose_mul, output_sign_adjoint, input_sign_adjoint] using
    congrArg Matrix.conjTranspose terminal_sign_transport

def terminalState (sign : Bool) : Density Joint :=
  nativeState alphabet terminalWord (matter.tensor (source sign))

theorem terminal_state_exchange :
    (terminalState false).matrix = outputSign * (terminalState true).matrix * outputSign := by
  let T := circuit alphabet terminalWord
  change T * (matter.tensor (source false)).matrix * Tᴴ =
    outputSign * (T * (matter.tensor (source true)).matrix * Tᴴ) * outputSign
  rw [← input_sign_exchange, ← Matrix.mul_assoc outputSign,
    ← Matrix.mul_assoc outputSign, terminal_sign_transport, Matrix.mul_assoc _ _ outputSign,
    terminal_adjoint_sign_transport]
  simp only [T, Matrix.mul_assoc]

theorem terminal_diagonal_equal (i : Joint) :
    (terminalState true).matrix i i = (terminalState false).matrix i i := by
  rw [terminal_state_exchange, outputSign, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i.2.val < 3 <;> simp [outputSignValue, h]

theorem terminal_population_equal (m : M) :
    population (terminalState true) m = population (terminalState false) m := by
  unfold population
  congr 1
  change (∑ a : Path, (terminalState true).matrix (a,m) (a,m)) =
    ∑ a : Path, (terminalState false).matrix (a,m) (a,m)
  exact Finset.sum_congr rfl (fun a _ => terminal_diagonal_equal (a,m))

private theorem population_congr {x y : Density Joint} (h : x.matrix = y.matrix) (m : M) :
    population x m = population y m := by
  unfold population
  congr 1
  change (∑ a : Path, x.matrix (a,m) (a,m)) = ∑ a : Path, y.matrix (a,m) (a,m)
  rw [h]

theorem actual_future_population_gap :
    population (nativeState alphabet continuation (terminalState true)) 0 -
      population (nativeState alphabet continuation (terminalState false)) 0 = -(4/25 : ℝ) := by
  have state_return (s : Bool) :
      (nativeState alphabet continuation (terminalState s)).matrix =
        (nativeState QuantumSixStatePopulation.alphabet QuantumSixStatePopulation.suffix
          (matter.tensor (source s))).matrix := by
    have cancel : circuit alphabet continuation * circuit alphabet terminalWord =
        circuit QuantumSixStatePopulation.alphabet QuantumSixStatePopulation.suffix := by
      rw [← circuit_append, actual_undo_continuation]
    change circuit alphabet continuation *
      (circuit alphabet terminalWord * (matter.tensor (source s)).matrix *
        (circuit alphabet terminalWord)ᴴ) * (circuit alphabet continuation)ᴴ = _
    rw [← Matrix.mul_assoc (circuit alphabet continuation),
      ← Matrix.mul_assoc (circuit alphabet continuation), Matrix.mul_assoc _ _ ((circuit alphabet continuation)ᴴ),
      ← Matrix.conjTranspose_mul, cancel]
    rfl
  rw [population_congr (state_return true), population_congr (state_return false)]
  exact QuantumSixStatePopulation.actual_suffix_population_gap

theorem actual_switch_weight (target : Process.Qubit → ℂ) (h : Process.Normalized target)
    (sign : Bool) (c : Process.Qubit) :
    Process.sectorWeight (Process.switch target ((source sign).reindex layout).marginalRight.matrix)
      c = 1/2 := by
  rw [Process.sectorWeight_switch target h, source_original_weights]

/-- All varying terminal geometry components agree, but the actual continuing population splits. -/
theorem actual_native_geometry_separation :
    (∀ m : M, population (terminalState true) m = population (terminalState false) m) ∧
    (∀ (target : Process.Qubit → ℂ), Process.Normalized target → ∀ c : Process.Qubit,
      Process.sectorWeight (Process.switch target ((source true).reindex layout).marginalRight.matrix)
        c = 1/2 ∧
      Process.sectorWeight (Process.switch target ((source false).reindex layout).marginalRight.matrix)
        c = 1/2) ∧
    (population (nativeState alphabet continuation (terminalState true)) 0 -
      population (nativeState alphabet continuation (terminalState false)) 0 = -(4/25 : ℝ)) :=
  ⟨terminal_population_equal,
    fun target h c => ⟨actual_switch_weight target h true c, actual_switch_weight target h false c⟩,
    actual_future_population_gap⟩

#print axioms terminal_return
#print axioms reverse_return
#print axioms actual_undo_continuation
#print axioms output_sign_actual_order
#print axioms terminal_sign_transport
#print axioms source_sign_exchange
#print axioms terminal_state_exchange
#print axioms terminal_population_equal
#print axioms actual_future_population_gap
#print axioms actual_switch_weight
#print axioms actual_native_geometry_separation

end SixBirdsQGGR.Verdict.QuantumSixStateTerminal
end
