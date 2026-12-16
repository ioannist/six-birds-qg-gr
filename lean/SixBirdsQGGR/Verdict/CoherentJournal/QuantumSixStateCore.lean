import SixBirdsQGGR.Verdict.CoherentJournal.QuantumSixStateComparison

/-! The 31 original local letters, with the native and temporal words
on one actual order/bus layout and the original common signal point. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1500
open scoped Matrix Kronecker ComplexOrder Classical BigOperators

namespace SixBirdsQGGR.Verdict.QuantumSixStateCore
open Mediation FixedMediatorWords ProcessEmbedding ConcreteSemantics
open QuantumSixStatePopulation (M layout matter)
open QuantumSixStateTerminal (Joint)

abbrev A := CMatrix Qubit Qubit
abbrev H : A := P2574.hadamard
abbrev X : A := Classification.pauliX
abbrev Z : A := Classification.pauliZ

def a1 : LocalPrimitive := ⟨X, OriginalTOPlusCore.a_unitary⟩
def b1 : LocalPrimitive := ⟨H * X, encoding_mul _ _ P2574.hadamard_valid a1.legal⟩
def a2 : LocalPrimitive :=
  ⟨H * Z, encoding_mul _ _ P2574.hadamard_valid (Classification.pauliBranch_isometry (1,0))⟩
def b2 : LocalPrimitive := ⟨H, P2574.hadamard_valid⟩

private theorem tensor_unitary (U V : A) (hU : IsEncoding U) (hV : IsEncoding V) :
    IsEncoding (U ⊗ₖ V) := OriginalTOPlusCore.tensor_unitary U V hU hV

def branch (c : Qubit) : CMatrix Path Path :=
  if c = 0 then (b1.matrix * a1.matrix) ⊗ₖ (b2.matrix * a2.matrix)
  else (a1.matrix * b1.matrix) ⊗ₖ (a2.matrix * b2.matrix)

theorem branch_valid (c : Qubit) : IsEncoding (branch c) := by
  unfold branch
  split_ifs
  · exact tensor_unitary _ _ (encoding_mul _ _ b1.legal a1.legal) (encoding_mul _ _ b2.legal a2.legal)
  · exact tensor_unitary _ _ (encoding_mul _ _ a1.legal b1.legal) (encoding_mul _ _ a2.legal b2.legal)

def temporal : TemporalSource := {OriginalNullWitness.temporal with
  a1 := a1
  b1 := b1
  a2 := a2
  b2 := b2
  operation := ControlledSchur.controlled branch
  legal := ControlledSchur.controlled_isometry branch branch_valid }

theorem actual_zych_law : ZychPrimitiveLaw temporal :=
  ⟨rfl, OriginalNullWitness.actual_zych_law.2⟩

private def orient (U V : LocalPrimitive) (c : Qubit) : A :=
  if c = 0 then U.matrix else V.matrix

private theorem orient_valid (U V : LocalPrimitive) (c : Qubit) :
    IsEncoding (orient U V c) := by
  unfold orient
  split_ifs
  · exact U.legal
  · exact V.legal

private def block {N : Type*} (U : Qubit → CMatrix N N) : CMatrix (N × M) (N × M) :=
  (ControlledSchur.controlled (fun m => U (layout m).1)).submatrix
    (Equiv.prodComm N M) (Equiv.prodComm N M)

private theorem block_mul {N : Type*} [Fintype N] [DecidableEq N] (U V : Qubit → CMatrix N N) :
    block U * block V = block (fun c => U c * V c) := by
  unfold block
  rw [Matrix.submatrix_mul_equiv, ControlledSchur.controlled_mul]

private theorem block_valid (U : Qubit → A) (hU : ∀ c, IsEncoding (U c)) :
    IsEncoding (block U) :=
  OriginalTOPlusCore.reindex_unitary _
    (ControlledSchur.controlled_isometry (fun m => U (layout m).1) (fun m => hU (layout m).1)) _

/-- There are eleven adjacency letters at each site, five remaining native
letters, and the four chronological controlled temporal letters. -/
inductive Code
  | retained (c : QuantumSixStateTerminal.Letter)
  | adjacentB (i : Fin 11)
  | temporal (t : Fin 4)

private def extraNative : Fin 5 → QuantumSixStateTerminal.Letter :=
  ![.inr .am, .inr .mb, .inr .bm, .inl .receiver, .inl .receiverInverse]

def decode : Fin 31 → Code :=
  Fin.append (fun i : Fin 11 => Code.retained (.inl (.adjacent i)))
    (Fin.append (fun i : Fin 11 => Code.adjacentB i)
      (Fin.append (fun i : Fin 5 => Code.retained (extraNative i)) Code.temporal))

def number : QuantumSixStateTerminal.Letter → Fin 31
  | .inl (.adjacent i) => i.castAdd 20
  | .inr .am => 22
  | .inr .mb => 23
  | .inr .bm => 24
  | .inl .receiver => 25
  | .inl .receiverInverse => 26

private theorem decode_number (c : QuantumSixStateTerminal.Letter) :
    decode (number c) = .retained c := by
  rcases c with i | i
  · cases i with
    | adjacent i => simp [decode, number]
    | receiver => rfl
    | receiverInverse => rfl
  · cases i <;> rfl

private def timeLab : Fin 4 → Lab := ![.a, .b, .a, .b]
private def timeBefore : Fin 4 → LocalPrimitive := ![a1,a2,b1,b2]
private def timeAfter : Fin 4 → LocalPrimitive := ![b1,b2,a1,a2]
private def timeBranches (t : Fin 4) : Qubit → A := orient (timeBefore t) (timeAfter t)

private def lab : Code → Lab
  | .retained c => QuantumSixStateTerminal.alphabet.lab c
  | .adjacentB _ => .b
  | .temporal t => timeLab t

private def operation : Code → CMatrix (Qubit × M) (Qubit × M)
  | .retained c => QuantumSixStateTerminal.alphabet.operation c
  | .adjacentB i => NativeFullPreparationRecord.perm (QuantumSixStatePopulation.adjacent i)
  | .temporal t => block (timeBranches t)

private theorem operation_unitary : ∀ c, IsEncoding (operation c)
  | .retained c => QuantumSixStateTerminal.alphabet.unitary c
  | .adjacentB i => NativeFullPreparationRecord.perm_valid (QuantumSixStatePopulation.adjacent i)
  | .temporal t => block_valid _ (orient_valid (timeBefore t) (timeAfter t))

def alphabet : NativeAlphabet (Fin 31) M :=
  ⟨lab ∘ decode, operation ∘ decode, fun c => operation_unitary (decode c)⟩

def nativeWord : List (Fin 31) := QuantumSixStateTerminal.terminalWord.map number
def continuation : List (Fin 31) := QuantumSixStateTerminal.continuation.map number
def temporalWord : List (Fin 31) := [27,28,29,30]

private theorem global_number (c : QuantumSixStateTerminal.Letter) :
    globalOperation alphabet (number c) = globalOperation QuantumSixStateTerminal.alphabet c := by
  change (match lab (decode (number c)) with
    | .a => ((1 : A) ⊗ₖ operation (decode (number c))).submatrix agLayout agLayout
    | .b => ((1 : A) ⊗ₖ operation (decode (number c))).submatrix bgLayout bgLayout) = _
  rw [decode_number]
  rfl

theorem circuit_number (word : List QuantumSixStateTerminal.Letter) :
    circuit alphabet (word.map number) = circuit QuantumSixStateTerminal.alphabet word := by
  induction word with
  | nil => rfl
  | cons c word ih => simp only [List.map_cons, circuit, global_number, ih]

theorem native_word_return :
    circuit alphabet nativeWord = circuit QuantumSixStateTerminal.alphabet QuantumSixStateTerminal.terminalWord :=
  circuit_number _

theorem continuation_return :
    circuit alphabet continuation = circuit QuantumSixStateTerminal.alphabet QuantumSixStateTerminal.continuation :=
  circuit_number _

private theorem global_a_block (U : Qubit → A) :
    ((1 : A) ⊗ₖ block U).submatrix agLayout agLayout = block (fun c => U c ⊗ₖ (1 : A)) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨x,y⟩,n⟩
  change (1 : A) b y * (if m=n then U (layout m).1 a x else 0) =
    if m=n then U (layout m).1 a x * (1 : A) b y else 0
  split_ifs <;> simp [mul_comm]

private theorem global_b_block (U : Qubit → A) :
    ((1 : A) ⊗ₖ block U).submatrix bgLayout bgLayout = block (fun c => (1 : A) ⊗ₖ U c) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨x,y⟩,n⟩
  change (1 : A) a x * (if m=n then U (layout m).1 b y else 0) =
    if m=n then (1 : A) a x * U (layout m).1 b y else 0
  split_ifs <;> simp

private theorem global_time_a1 :
    globalOperation alphabet 27 = block (fun c => (orient a1 b1 c) ⊗ₖ (1 : A)) :=
  global_a_block (orient a1 b1)
private theorem global_time_a2 :
    globalOperation alphabet 28 = block (fun c => (1 : A) ⊗ₖ (orient a2 b2 c)) :=
  global_b_block (orient a2 b2)
private theorem global_time_b1 :
    globalOperation alphabet 29 = block (fun c => (orient b1 a1 c) ⊗ₖ (1 : A)) :=
  global_a_block (orient b1 a1)
private theorem global_time_b2 :
    globalOperation alphabet 30 = block (fun c => (1 : A) ⊗ₖ (orient b2 a2 c)) :=
  global_b_block (orient b2 a2)

theorem temporal_word_return : circuit alphabet temporalWord = block branch := by
  simp only [temporalWord, circuit, Matrix.one_mul,
    global_time_a1, global_time_a2, global_time_b1, global_time_b2, block_mul]
  apply congrArg block
  funext c
  fin_cases c <;>
    simp [branch, orient, ← Matrix.mul_kronecker_mul]

abbrev core : FrozenCarrier.Theory := QuantumSixStateComparison.core alphabet nativeWord

def busLayout : Joint ≃ ((Qubit × Path) × Fin 3) :=
  ((Equiv.prodCongr (Equiv.refl Path) layout).trans (Equiv.prodAssoc Path Qubit (Fin 3)).symm).trans
    (Equiv.prodCongr (Equiv.prodComm Path Qubit) (Equiv.refl (Fin 3)))

theorem actual_temporal_word :
    circuit alphabet temporalWord = (temporal.operation ⊗ₖ (1 : CMatrix (Fin 3) (Fin 3))).submatrix
      busLayout busLayout := by
  rw [temporal_word_return]
  ext ⟨a,m⟩ ⟨b,n⟩
  change (if m=n then branch (layout m).1 a b else 0) =
    (if (layout m).1=(layout n).1 then branch (layout m).1 a b else 0) *
      (1 : CMatrix (Fin 3) (Fin 3)) (layout m).2 (layout n).2
  by_cases h : m=n
  · subst n
    simp
  · by_cases hc : (layout m).1=(layout n).1
    · have hs : (layout m).2 ≠ (layout n).2 := fun hs => h (layout.injective (Prod.ext hc hs))
      simp [h, hc, hs]
    · simp [h, hc]

def pointKet (c : Qubit) : ℂ := if c = 0 then 20/29 else 21/29

def pointControl : Density Qubit :=
  Density.pure pointKet (by norm_num [pointKet, Fin.sum_univ_two, map_div₀, map_ofNat])

def pointMediator : Density M :=
  (pointControl.tensor (Density.basis (0 : Fin 3))).reindex layout.symm

def point : FrozenCarrier.Preparation core :=
  ⟨matter, pointMediator, Process.Parents.basisTarget 0, Process.Parents.basisTarget_normalized 0⟩

theorem point_control_return :
    (FrozenCarrier.orderControl core point).matrix = pointControl.matrix := by
  ext c d
  change (∑ s : Fin 3, ((pointControl.tensor (Density.basis (0 : Fin 3))).matrix).submatrix
    layout.symm.symm layout.symm.symm (layout.symm (c,s)) (layout.symm (d,s))) = _
  simp only [Equiv.symm_symm, Matrix.submatrix_apply, Equiv.apply_symm_apply, Density.tensor,
    Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  rw [show (∑ s : Fin 3, (Density.basis (0 : Fin 3)).matrix s s) = 1 from
    (Density.basis (0 : Fin 3)).trace_one, mul_one]

theorem point_positive_order (c : Qubit) :
    0 < ((FrozenCarrier.orderControl core point).matrix c c).re := by
  rw [point_control_return]
  fin_cases c <;> norm_num [pointControl, Density.pure, pointKet, Matrix.vecMulVec_apply,
    Complex.mul_re, Complex.div_re, Complex.div_im]

theorem point_matter_separable : Classification.SeparableMatrix point.matter.matrix :=
  Classification.product_density_separable _ _

theorem temporal_branch_zero : branch 0 = H ⊗ₖ Z := by
  change ((H * X) * X) ⊗ₖ (H * (H * Z)) = _
  rw [Matrix.mul_assoc H, P2574.pauliX_sq, Matrix.mul_one, ← Matrix.mul_assoc H H,
    P2574.hadamard_sq, Matrix.one_mul]

theorem temporal_branch_one : branch 1 = (X * (H * X)) ⊗ₖ X := by
  change (X * (H * X)) ⊗ₖ ((H * Z) * H) = _
  rw [P2574.hadamard_Z_hadamard]

#print axioms actual_zych_law
#print axioms alphabet
#print axioms native_word_return
#print axioms continuation_return
#print axioms actual_temporal_word
#print axioms point_control_return
#print axioms point_positive_order
#print axioms point_matter_separable
#print axioms temporal_branch_zero
#print axioms temporal_branch_one

end SixBirdsQGGR.Verdict.QuantumSixStateCore
end
