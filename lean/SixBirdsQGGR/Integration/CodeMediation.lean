import SixBirdsQGGR.Foundation.KrausAmplification
import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.BasisStates
import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Codes.Code8
import SixBirdsQGGR.Codes.Code16Flat
import SixBirdsQGGR.Join.Instances
import SixBirdsQGGR.Adequacy.SAU
import SixBirdsQGGR.Mediation.SevenWitnessesExecution

/-! P3427 unexecuted Source. Actual finite isometric-code channels, not a
record of desired commutation equations. The complement branch makes each
constructed physical map trace preserving on its entire physical carrier.
All output identities below hold on arbitrary complex matrices. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Integration.CodeInterface

universe u v w z
variable {L : Type u} {P : Type v} {M : Type w} {X : Type z}
  [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]

def encoded (V : CMatrix P L) (A : CMatrix L L) : CMatrix P P := V * A * Vᴴ
def complement (V : CMatrix P L) : CMatrix P P := 1 - V * Vᴴ

theorem encoded_adjoint (V : CMatrix P L) (A : CMatrix L L) :
    (encoded V A)ᴴ = encoded V Aᴴ := by
  simp only [encoded, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem encoded_mul (V : CMatrix P L) (hV : IsEncoding V) (A B : CMatrix L L) :
    encoded V A * encoded V B = encoded V (A * B) := by
  calc
    _ = V * A * (Vᴴ * V) * B * Vᴴ := by simp only [encoded, Matrix.mul_assoc]
    _ = encoded V (A * B) := by
      rw [hV]
      simp only [encoded, Matrix.mul_one, Matrix.mul_assoc]

theorem encoded_sum {I : Type*} [Fintype I] (V : CMatrix P L)
    (A : I → CMatrix L L) : (∑ i, encoded V (A i)) = encoded V (∑ i, A i) := by
  simp only [encoded, Matrix.mul_sum, Matrix.sum_mul]

theorem encoded_compression (V : CMatrix P L) (hV : IsEncoding V)
    (A : CMatrix L L) : Vᴴ * encoded V A * V = A := by
  calc
    _ = (Vᴴ * V) * A * (Vᴴ * V) := by simp only [encoded, Matrix.mul_assoc]
    _ = A := by rw [hV, Matrix.one_mul, Matrix.mul_one]

theorem encoded_pairing (V : CMatrix P L) (hV : IsEncoding V)
    (A O : CMatrix L L) : Matrix.trace (encoded V O * encoded V A) = Matrix.trace (O * A) := by
  change Matrix.trace (encoded V O * (V * A * Vᴴ)) = Matrix.trace (O * A)
  rw [trace_encoded_pairing, encoded_compression V hV]

theorem complement_adjoint (V : CMatrix P L) : (complement V)ᴴ = complement V := by
  simp only [complement, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem complement_encoding (V : CMatrix P L) (hV : IsEncoding V) : complement V * V = 0 := by
  change (1 - V * Vᴴ) * V = 0
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]

theorem complement_square (V : CMatrix P L) (hV : IsEncoding V) :
    complement V * complement V = complement V := by
  change complement V * (1 - V * Vᴴ) = complement V
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    complement_encoding V hV, Matrix.zero_mul, sub_zero]

def physicalKraus {I : Type*} (V : CMatrix P L) (K : I → CMatrix L L) :
    Option I → CMatrix P P
  | none => complement V
  | some i => encoded V (K i)

theorem physicalKraus_complete {I : Type*} [Fintype I]
    (V : CMatrix P L) (hV : IsEncoding V) (K : I → CMatrix L L)
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (physicalKraus V K i)ᴴ * physicalKraus V K i = 1 := by
  rw [Fintype.sum_option]
  change (complement V)ᴴ * complement V +
    (∑ i, (encoded V (K i))ᴴ * encoded V (K i)) = 1
  simp_rw [encoded_adjoint, encoded_mul V hV]
  rw [encoded_sum, hK, complement_adjoint, complement_square V hV]
  change (1 - V * Vᴴ) + V * 1 * Vᴴ = 1
  rw [Matrix.mul_one, sub_add_cancel]

theorem physicalKraus_return {I : Type*} [Fintype I]
    (V : CMatrix P L) (hV : IsEncoding V) (K : I → CMatrix L L)
    (A : CMatrix L L) :
    krausMap (physicalKraus V K) (encoded V A) = encoded V (krausMap K A) := by
  have hz : complement V * encoded V A * (complement V)ᴴ = 0 := by
    change complement V * (V * A * Vᴴ) * (complement V)ᴴ = 0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, complement_encoding V hV]
    simp only [Matrix.zero_mul]
  change (∑ i, physicalKraus V K i * encoded V A * (physicalKraus V K i)ᴴ) = _
  rw [Fintype.sum_option]
  change complement V * encoded V A * (complement V)ᴴ +
    (∑ i, encoded V (K i) * encoded V A * (encoded V (K i))ᴴ) = _
  rw [hz, zero_add]
  simp_rw [encoded_adjoint, encoded_mul V hV]
  exact encoded_sum V (fun i => K i * A * (K i)ᴴ)

def physicalChannel (V : CMatrix P L) (hV : IsEncoding V) (C : KrausChannel L) :
    KrausChannel P :=
  KrausChannel.ofFamily (physicalKraus V C.operator)
    (physicalKraus_complete V hV C.operator C.complete)

theorem physicalChannel_return (V : CMatrix P L) (hV : IsEncoding V)
    (C : KrausChannel L) (A : CMatrix L L) :
    krausMap (physicalChannel V hV C).operator (encoded V A) =
      encoded V (krausMap C.operator A) := by
  rw [physicalChannel, KrausChannel.ofFamily_krausMap]
  exact physicalKraus_return V hV C.operator A

theorem isometry_channel_action (T : CMatrix L L) (hT : IsEncoding T) (A : CMatrix L L) :
    krausMap (KrausChannel.ofIsometry T hT).operator A = T * A * Tᴴ := by
  change (∑ _ : Fin 1, T * A * Tᴴ) = _
  rw [Fin.sum_univ_one]

def run {Code : Type*} (C : Code → KrausChannel L) (s : List Code)
    (A : CMatrix L L) : CMatrix L L := s.foldl (fun B c => krausMap (C c).operator B) A

theorem word_return {Code : Type*} (V : CMatrix P L) (hV : IsEncoding V)
    (C : Code → KrausChannel L) (s : List Code) (A : CMatrix L L) :
    run (fun c => physicalChannel V hV (C c)) s (encoded V A) = encoded V (run C s A) := by
  induction s generalizing A with
  | nil => rfl
  | cons c s ih =>
      change run (fun c => physicalChannel V hV (C c)) s
        (krausMap (physicalChannel V hV (C c)).operator (encoded V A)) =
        encoded V (run C s (krausMap (C c).operator A))
      rw [physicalChannel_return V hV, ih]

theorem word_readout_return {Code : Type*} (V : CMatrix P L) (hV : IsEncoding V)
    (C : Code → KrausChannel L) (s : List Code) (A O : CMatrix L L) :
    Matrix.trace (encoded V O * run (fun c => physicalChannel V hV (C c)) s (encoded V A)) =
      Matrix.trace (O * run C s A) := by
  rw [word_return V hV, encoded_pairing V hV]

def jointEncoding (V : CMatrix P L) : CMatrix (P × M) (L × M) := V ⊗ₖ 1

theorem jointEncoding_isometry (V : CMatrix P L) (hV : IsEncoding V) :
    IsEncoding (jointEncoding (M := M) V) := by
  change (V ⊗ₖ (1 : CMatrix M M))ᴴ * (V ⊗ₖ 1) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hV, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

theorem encoded_tensor (V : CMatrix P L) (A : CMatrix L L) (S : CMatrix M M) :
    encoded V A ⊗ₖ S = encoded (jointEncoding V) (A ⊗ₖ S) := by
  simp only [encoded, jointEncoding, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Ordinary partial trace commutes with the same physical encoding; no
surjectivity, product-state input or hidden purifier is assumed. -/
theorem partialTrace_encoding (V : CMatrix P L) (B : CMatrix (L × M) (L × M)) :
    partialTraceRight (encoded (jointEncoding V) B) = encoded V (partialTraceRight B) := by
  have he (p q : P) (a b : M) :
      encoded (jointEncoding V) B (p,a) (q,b) =
        ∑ j : L, ∑ i : L, V p i * B (i,a) (j,b) * star (V q j) := by
    have hs (j : L) (c : M) :
        (starRingEnd ℂ) (if b = c then V q j else 0) =
          if b = c then (starRingEnd ℂ) (V q j) else 0 := by
      by_cases h : b = c <;> simp only [h, ite_true, ite_false, map_zero]
    simp [encoded, jointEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      hs, ite_mul, mul_ite, Finset.sum_mul, Finset.mul_sum]
  ext p q
  change (∑ a : M, encoded (jointEncoding V) B (p,a) (q,a)) = _
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Eq.trans (b := ∑ j : L, ∑ i : L, ∑ a : M,
    V p i * B (i,a) (j,a) * star (V q j))
  · apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_comm
  · simp only [encoded, Matrix.mul_apply, Matrix.conjTranspose_apply, partialTraceRight,
      Finset.sum_mul, Finset.mul_sum]

def codePath {S : Type*} (e : X × S ≃ L) (l : L) : X := (e.symm l).1
def codeBranch (path : L → X) (U : X → CMatrix M M) : L → CMatrix M M := fun l => U (path l)

def conditionalDensity (path : L → X) (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (l : L) : Density M := σ.encode (U (path l)) (hU (path l))

theorem conditionalDensity_matrix (path : L → X) (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (l : L) :
    (conditionalDensity path σ U hU l).matrix = U (path l) * σ.matrix * (U (path l))ᴴ := rfl

def mediatorOutput (path : L → X) (U : X → CMatrix M M)
    (S : CMatrix M M) (A : CMatrix L L) : CMatrix L L :=
  partialTraceRight (Mediation.ControlledSchur.controlled (codeBranch path U) * (A ⊗ₖ S) *
    (Mediation.ControlledSchur.controlled (codeBranch path U))ᴴ)

theorem mediatorOutput_entry (path : L → X) (U : X → CMatrix M M)
    (S : CMatrix M M) (A : CMatrix L L) (i j : L) :
    mediatorOutput path U S A i j = Mediation.ControlledSchur.gram S U (path i) (path j) * A i j := by
  rw [mediatorOutput, Mediation.ControlledSchur.partial_trace_schur]
  rfl

def pathReduce {S : Type*} [Fintype S] (e : X × S ≃ L) (A : CMatrix L L) : CMatrix X X :=
  partialTraceRight (A.submatrix e e)

theorem pathReduce_mediation {S : Type*} [Fintype S] (e : X × S ≃ L)
    (U : X → CMatrix M M) (σ : CMatrix M M) (A : CMatrix L L) :
    pathReduce e (mediatorOutput (codePath e) U σ A) =
      Mediation.ControlledSchur.schur (Mediation.ControlledSchur.gram σ U) (pathReduce e A) := by
  ext x y
  change (∑ s : S, mediatorOutput (codePath e) U σ A (e (x,s)) (e (y,s))) =
    Mediation.ControlledSchur.gram σ U x y * ∑ s : S, A (e (x,s)) (e (y,s))
  simp only [mediatorOutput_entry, codePath, Equiv.symm_apply_apply]
  rw [Finset.mul_sum]

theorem pathReduce_tensor {S : Type*} [Fintype S] (e : X × S ≃ L)
    (A : CMatrix X X) (ρ : Density S) :
    pathReduce e ((A ⊗ₖ ρ.matrix).submatrix e.symm e.symm) = A := by
  ext x y
  change (∑ s : S, (A ⊗ₖ ρ.matrix) (e.symm (e (x,s))) (e.symm (e (y,s)))) = A x y
  simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  rw [← Finset.mul_sum]
  change A x y * Matrix.trace ρ.matrix = A x y
  rw [ρ.trace_one, mul_one]

def physicalMediation (V : CMatrix P L) (hV : IsEncoding V)
    (path : L → X) (U : X → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    KrausChannel (P × M) :=
  physicalChannel (jointEncoding V) (jointEncoding_isometry V hV)
    (KrausChannel.ofIsometry (Mediation.ControlledSchur.controlled (codeBranch path U))
      (Mediation.ControlledSchur.controlled_isometry _ (fun l => hU (path l))))

theorem physicalMediation_joint_return (V : CMatrix P L) (hV : IsEncoding V)
    (path : L → X) (U : X → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (A : CMatrix L L) :
    krausMap (physicalMediation V hV path U hU).operator (encoded V A ⊗ₖ S) =
      encoded (jointEncoding V)
        (Mediation.ControlledSchur.controlled (codeBranch path U) * (A ⊗ₖ S) *
          (Mediation.ControlledSchur.controlled (codeBranch path U))ᴴ) := by
  rw [encoded_tensor]
  unfold physicalMediation
  rw [physicalChannel_return]
  simp only [KrausChannel.ofIsometry, krausMap, Fin.sum_univ_one]

theorem physicalMediation_output_return (V : CMatrix P L) (hV : IsEncoding V)
    (path : L → X) (U : X → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (A : CMatrix L L) :
    partialTraceRight
      (krausMap (physicalMediation V hV path U hU).operator (encoded V A ⊗ₖ S)) =
        encoded V (mediatorOutput path U S A) := by
  rw [physicalMediation_joint_return, partialTrace_encoding]
  rfl

/-- The conditional state is derived from an actual native diagonal block,
not supplied as a channel or readout equality. -/
theorem conditional_native_block (path : L → X) (U : X → CMatrix M M)
    (S : CMatrix M M) (l : L) (a b : M) :
    (Mediation.ControlledSchur.controlled (codeBranch path U) *
      ((Density.basis l).matrix ⊗ₖ S) *
      (Mediation.ControlledSchur.controlled (codeBranch path U))ᴴ) (l,a) (l,b) =
        (U (path l) * S * (U (path l))ᴴ) a b := by
  rw [Mediation.ControlledSchur.controlled_conjugation_entry]
  rw [Density.basis_matrix]
  change (if l = l ∧ l = l then (1 : ℂ) else 0) *
    (U (path l) * S * (U (path l))ᴴ) a b = _
  rw [if_pos ⟨rfl, rfl⟩, one_mul]

theorem conditional_native_tensor (path : L → X) (U : X → CMatrix M M)
    (S : CMatrix M M) (l : L) :
    Mediation.ControlledSchur.controlled (codeBranch path U) *
      ((Density.basis l).matrix ⊗ₖ S) *
      (Mediation.ControlledSchur.controlled (codeBranch path U))ᴴ =
        (Density.basis l).matrix ⊗ₖ (U (path l) * S * (U (path l))ᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Mediation.ControlledSchur.controlled_conjugation_entry]
  simp only [Matrix.kroneckerMap_apply]
  rw [Density.basis_matrix]
  by_cases hi : i = l <;> by_cases hj : j = l
  · subst i
    subst j
    rfl
  · simp only [Matrix.single_apply, Ne.symm hj, and_false, ite_false, zero_mul]
  · simp only [Matrix.single_apply, Ne.symm hi, false_and, ite_false, zero_mul]
  · simp only [Matrix.single_apply, Ne.symm hi, false_and, ite_false, zero_mul]

theorem joint_readout_compression (V : CMatrix P L) (hV : IsEncoding V)
    (E : CMatrix M M) :
    (jointEncoding (M := M) V)ᴴ * ((1 : CMatrix P P) ⊗ₖ E) *
      jointEncoding (M := M) V =
      (1 : CMatrix L L) ⊗ₖ E := by
  change (V ⊗ₖ (1 : CMatrix M M))ᴴ * ((1 : CMatrix P P) ⊗ₖ E) *
    (V ⊗ₖ (1 : CMatrix M M)) = (1 : CMatrix L L) ⊗ₖ E
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  calc
    (Vᴴ ⊗ₖ (1 : CMatrix M M)) * ((1 : CMatrix P P) ⊗ₖ E) *
        (V ⊗ₖ (1 : CMatrix M M)) =
      ((Vᴴ * (1 : CMatrix P P)) * V) ⊗ₖ (((1 : CMatrix M M) * E) * 1) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    _ = (Vᴴ * V) ⊗ₖ E := by simp only [Matrix.mul_one, Matrix.one_mul]
    _ = (1 : CMatrix L L) ⊗ₖ E := by rw [hV]

/-- Actual physical Born return on each encoded basis preparation, using
precisely the same M and the actual constructed physical joint channel. -/
theorem physical_conditional_born (V : CMatrix P L) (hV : IsEncoding V)
    (path : L → X) (U : X → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S E : CMatrix M M) (l : L) :
    Matrix.trace (((1 : CMatrix P P) ⊗ₖ E) *
      krausMap (physicalMediation V hV path U hU).operator
        (encoded V (Density.basis l).matrix ⊗ₖ S)) =
      Matrix.trace (E * (U (path l) * S * (U (path l))ᴴ)) := by
  rw [physicalMediation_joint_return]
  change Matrix.trace (((1 : CMatrix P P) ⊗ₖ E) *
    (jointEncoding (M := M) V *
      (Mediation.ControlledSchur.controlled (codeBranch path U) *
        ((Density.basis l).matrix ⊗ₖ S) *
        (Mediation.ControlledSchur.controlled (codeBranch path U))ᴴ) *
      (jointEncoding (M := M) V)ᴴ)) = _
  rw [trace_encoded_pairing, joint_readout_compression (M := M) V hV,
    conditional_native_tensor]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
    (Density.basis l).trace_one, one_mul]

theorem trace_reindex {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (C : CMatrix B B) : Matrix.trace (C.submatrix e e) = Matrix.trace C :=
  e.sum_comp (fun i => C i i)

theorem trace_reindex_pairing {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (E : CMatrix B B) (C : CMatrix A A) :
    Matrix.trace (E.submatrix e e * C) = Matrix.trace (E * C.submatrix e.symm e.symm) := by
  calc
    _ = Matrix.trace ((E.submatrix e e * C).submatrix e.symm e.symm) := (trace_reindex e.symm _).symm
    _ = _ := by
      rw [← Matrix.submatrix_mul_equiv (E.submatrix e e) C e.symm e.symm e.symm]
      have he : (E.submatrix e e).submatrix e.symm e.symm = E := by
        ext i j
        change E (e (e.symm i)) (e (e.symm j)) = E i j
        rw [e.apply_symm_apply, e.apply_symm_apply]
      rw [he]

theorem partialTrace_pairing (E : CMatrix L L) (B : CMatrix (L × M) (L × M)) :
    Matrix.trace ((E ⊗ₖ (1 : CMatrix M M)) * B) = Matrix.trace (E * partialTraceRight B) := by
  have he (i j : L) (a b : M) :
      ((E ⊗ₖ (1 : CMatrix M M)) * B) (i,a) (j,b) = ∑ k : L, E i k * B (k,a) (j,b) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, ite_mul]
  change (∑ p : L × M, ((E ⊗ₖ (1 : CMatrix M M)) * B) p p) = _
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  calc
    _ = ∑ i : L, ∑ k : L, ∑ a : M, E i k * B (k,a) (i,a) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      change (∑ i : L, ∑ k : L, ∑ a : M, E i k * B (k,a) (i,a)) =
        ∑ i : L, (E * partialTraceRight B) i i
      simp only [Matrix.mul_apply, partialTraceRight, Finset.mul_sum]

end SixBirdsQGGR.Integration.CodeInterface

#print axioms SixBirdsQGGR.Integration.CodeInterface.physicalKraus_complete
#print axioms SixBirdsQGGR.Integration.CodeInterface.physicalChannel_return
#print axioms SixBirdsQGGR.Integration.CodeInterface.word_return
#print axioms SixBirdsQGGR.Integration.CodeInterface.word_readout_return
#print axioms SixBirdsQGGR.Integration.CodeInterface.partialTrace_encoding
#print axioms SixBirdsQGGR.Integration.CodeInterface.pathReduce_mediation
#print axioms SixBirdsQGGR.Integration.CodeInterface.physicalMediation_joint_return
#print axioms SixBirdsQGGR.Integration.CodeInterface.physicalMediation_output_return
#print axioms SixBirdsQGGR.Integration.CodeInterface.conditional_native_tensor
#print axioms SixBirdsQGGR.Integration.CodeInterface.physical_conditional_born
#print axioms SixBirdsQGGR.Integration.CodeInterface.partialTrace_pairing


/-! P3427 unexecuted original INT.CODE construction. Logical carriers remain
Fin8 and Fin16; physical carriers remain Fin36 and Fin64. The same mediator
and fragment subsets are retained. Complement-channel extensions below are
global physical operations; wedge locality is asserted only by the actual
left/right recovery intertwiners. No physical wedge-local implementation of
the sector-mixing Hadamard or of a general mediation channel is asserted. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Integration.CodeMediation
open CodeInterface

abbrev Path := Fin 4
def massBits : (Fin 2 × Fin 2) ≃ Path := finProdFinEquiv
def roles8 : Path × Fin 2 ≃ Fin 8 := finProdFinEquiv
def roles16 : Path × Fin 4 ≃ Fin 16 := finProdFinEquiv
def encoding8 : CMatrix (Fin 36) (Fin 8) := Code8.encoding Code8.edgeCoefficient
def encoding16 : CMatrix (Fin 64) (Fin 16) := Code16Flat.encoding

theorem encoding8_isometry : IsEncoding encoding8 := Code8.actual_encoding_isometry
theorem encoding16_isometry : IsEncoding encoding16 := Code16Flat.encoding_isometry

/-- These are the original index orders, not an exchange of masses and wedges. -/
theorem roles8_coordinates (g a b : Fin 2) :
    (roles8 (massBits (g,a),b)).val = 4*g.val + 2*a.val + b.val := by
  change b.val + 2 * (a.val + 2 * g.val) = _
  omega

theorem roles16_coordinates (x a b : Fin 2) (y : Fin 2) :
    (roles16 (massBits (x,y),massBits (a,b))).val =
      4*(2*x.val+y.val) + 2*a.val+b.val := by
  change (b.val + 2 * a.val) + 4 * (y.val + 2 * x.val) = _
  omega

theorem roles16_original (x ab : Fin 2 × Fin 2) :
    roles16 (massBits x,massBits ab) = Code16Flat.massMatterEquiv (x,ab) := rfl

/-- Every physical left/right wedge expectation is retained after ANY logical
output. This is the locality claim actually used, with the original 6D sides. -/
theorem code8_left_readout (O : Fin 2 → CMatrix (Fin 2) (Fin 2))
    (A : CMatrix (Fin 8) (Fin 8)) :
    Matrix.trace (Code8.liftLeft (Code8.physicalBlock O) * encoded encoding8 A) =
      Matrix.trace (Code8.logicalLeft O * A) := Code8.expectation_recovery_left O A

theorem code8_right_readout (O : Fin 2 → CMatrix (Fin 2) (Fin 2))
    (A : CMatrix (Fin 8) (Fin 8)) :
    Matrix.trace (Code8.liftRight (Code8.physicalBlock O) * encoded encoding8 A) =
      Matrix.trace (Code8.logicalRight O * A) := Code8.expectation_recovery_right O A

theorem code16_left_readout (O : Fin 4 → CMatrix (Fin 2) (Fin 2))
    (A : CMatrix (Fin 16) (Fin 16)) :
    Matrix.trace (Code16Flat.leftPhysical O * encoded encoding16 A) =
      Matrix.trace (Code16Flat.leftWedge O * A) := by
  change Matrix.trace (Code16Flat.leftPhysical O *
    (encoding16 * A * encoding16ᴴ)) = _
  rw [trace_encoded_pairing]
  have h := congrArg (fun B => encoding16ᴴ * B) (Code16Flat.intertwine_left O)
  change encoding16ᴴ * (Code16Flat.leftPhysical O * encoding16) =
    encoding16ᴴ * (encoding16 * Code16Flat.leftWedge O) at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, encoding16_isometry, Matrix.one_mul] at h
  rw [h]

theorem code16_right_readout (O : Fin 4 → CMatrix (Fin 2) (Fin 2))
    (A : CMatrix (Fin 16) (Fin 16)) :
    Matrix.trace (Code16Flat.rightPhysical O * encoded encoding16 A) =
      Matrix.trace (Code16Flat.rightWedge O * A) := by
  change Matrix.trace (Code16Flat.rightPhysical O *
    (encoding16 * A * encoding16ᴴ)) = _
  rw [trace_encoded_pairing]
  have h := congrArg (fun B => encoding16ᴴ * B) (Code16Flat.intertwine_right O)
  change encoding16ᴴ * (Code16Flat.rightPhysical O * encoding16) =
    encoding16ᴴ * (encoding16 * Code16Flat.rightWedge O) at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, encoding16_isometry, Matrix.one_mul] at h
  rw [h]

section NativeMediation
variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Native return for arbitrary complex full-code inputs, including inputs
correlated with the retained matter spectators. -/
theorem code8_native_return (U : Path → CMatrix M M) (S : CMatrix M M)
    (A : CMatrix (Fin 8) (Fin 8)) :
    pathReduce roles8 (mediatorOutput (codePath roles8) U S A) =
      Mediation.ControlledSchur.schur (Mediation.ControlledSchur.gram S U) (pathReduce roles8 A) := pathReduce_mediation roles8 U S A

theorem code16_native_return (U : Path → CMatrix M M) (S : CMatrix M M)
    (A : CMatrix (Fin 16) (Fin 16)) :
    pathReduce roles16 (mediatorOutput (codePath roles16) U S A) =
      Mediation.ControlledSchur.schur (Mediation.ControlledSchur.gram S U) (pathReduce roles16 A) := pathReduce_mediation roles16 U S A

theorem code8_physical_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (A : CMatrix (Fin 8) (Fin 8)) :
    partialTraceRight (krausMap
      (physicalMediation encoding8 encoding8_isometry (codePath roles8) U hU).operator
      (encoded encoding8 A ⊗ₖ S)) =
        encoded encoding8 (mediatorOutput (codePath roles8) U S A) :=
  physicalMediation_output_return encoding8 encoding8_isometry _ U hU S A

theorem code16_physical_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (A : CMatrix (Fin 16) (Fin 16)) :
    partialTraceRight (krausMap
      (physicalMediation encoding16 encoding16_isometry (codePath roles16) U hU).operator
      (encoded encoding16 A ⊗ₖ S)) =
        encoded encoding16 (mediatorOutput (codePath roles16) U S A) :=
  physicalMediation_output_return encoding16 encoding16_isometry _ U hU S A

def physicalPathOutput8 (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (A : CMatrix (Fin 8) (Fin 8)) : CMatrix Path Path :=
  pathReduce roles8 (encoding8ᴴ * partialTraceRight (krausMap
    (physicalMediation encoding8 encoding8_isometry (codePath roles8) U hU).operator
    (encoded encoding8 A ⊗ₖ S)) * encoding8)

def physicalPathOutput16 (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (A : CMatrix (Fin 16) (Fin 16)) : CMatrix Path Path :=
  pathReduce roles16 (encoding16ᴴ * partialTraceRight (krausMap
    (physicalMediation encoding16 encoding16_isometry (codePath roles16) U hU).operator
    (encoded encoding16 A ⊗ₖ S)) * encoding16)

theorem physicalPathOutput8_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (A : CMatrix (Fin 8) (Fin 8)) :
    physicalPathOutput8 U hU S A = pathReduce roles8 (mediatorOutput (codePath roles8) U S A) := by
  unfold physicalPathOutput8
  rw [code8_physical_return, encoded_compression encoding8 encoding8_isometry]

theorem physicalPathOutput16_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (A : CMatrix (Fin 16) (Fin 16)) :
    physicalPathOutput16 U hU S A = pathReduce roles16 (mediatorOutput (codePath roles16) U S A) := by
  unfold physicalPathOutput16
  rw [code16_physical_return, encoded_compression encoding16 encoding16_isometry]

end NativeMediation

/-! Exact controlled-pi endpoint used by both original SAU families. The
one-dimensional mediator is explicit and retains its original state; the
phase bridge below proves the actual exponential convention. This includes
the declared GLOBAL path phase, not an AG/BG-only scalar-mediator synthesis
or a claim of physical wedge locality. -/
def phaseSign (x : Path) : ℂ := if x = 3 then -1 else 1
def phaseBranch (x : Path) : CMatrix (Fin 1) (Fin 1) := Matrix.diagonal (fun _ => phaseSign x)

theorem phaseSign_exponential (x : Path) : Mediation.UniformIndexedWitnesses.phase (Mediation.UniformFragmentClassification.phaseTable x) = phaseSign x := by
  have h := congrFun Mediation.UniformFragmentClassification.phaseTable_dictionary x
  rw [Mediation.UniformFragmentClassification.original_phase_pi_value] at h
  fin_cases x <;> exact h

theorem phaseBranch_isometry (x : Path) : IsEncoding (phaseBranch x) := by
  change (phaseBranch x)ᴴ * phaseBranch x = 1
  ext a b
  fin_cases a <;> fin_cases b
  by_cases hx : x = 3 <;>
    norm_num [phaseBranch, phaseSign, hx, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem phaseBranch_gram (x y : Path) :
    Mediation.ControlledSchur.gram (Density.basis (0 : Fin 1)).matrix phaseBranch x y = phaseSign x * star (phaseSign y) := by
  change Matrix.trace ((Density.basis (0 : Fin 1)).matrix * (phaseBranch y)ᴴ * phaseBranch x) = _
  rw [Density.basis_matrix]
  fin_cases x <;> fin_cases y <;>
    norm_num [phaseBranch, phaseSign, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.single_apply] <;> ring

def phaseDiagonal {L : Type*} [Fintype L] [DecidableEq L] (path : L → Path) : CMatrix L L :=
  Matrix.diagonal (fun l => phaseSign (path l))

theorem phase_mediation {L : Type*} [Fintype L] [DecidableEq L]
    (path : L → Path) (A : CMatrix L L) :
    mediatorOutput path phaseBranch (Density.basis (0 : Fin 1)).matrix A =
      phaseDiagonal path * A * (phaseDiagonal path)ᴴ := by
  ext i j
  rw [mediatorOutput_entry, phaseBranch_gram]
  simp only [phaseDiagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  change phaseSign (path i) * star (phaseSign (path j)) * A i j =
    phaseSign (path i) * A i j * star (phaseSign (path j))
  ring

theorem phaseDiagonal_tensor {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (e : Path × S ≃ L) :
    phaseDiagonal (codePath e) =
      ((Matrix.diagonal phaseSign) ⊗ₖ (1 : CMatrix S S)).submatrix e.symm e.symm := by
  change _ = ((Matrix.diagonal phaseSign) ⊗ₖ Matrix.diagonal (fun _ : S => (1 : ℂ))).submatrix _ _
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.submatrix_diagonal _ _ e.symm.injective]
  ext i j
  simp only [phaseDiagonal, codePath, Function.comp_apply, mul_one]
  rfl

theorem code8_phase_gate : phaseDiagonal (codePath roles8) = QubitGates.cz := by
  ext i j
  delta phaseDiagonal codePath roles8 QubitGates.cz QubitGates.czPhase
  delta finProdFinEquiv
  fin_cases i <;> fin_cases j <;> norm_num [phaseSign, Matrix.diagonal_apply, Fin.ext_iff]

theorem label_phase_gate : Matrix.diagonal phaseSign = FamilyB.cz := by
  ext i j
  delta FamilyB.cz
  fin_cases i <;> fin_cases j <;> norm_num [phaseSign, Matrix.diagonal_apply, Fin.ext_iff]

theorem code16_phase_gate : phaseDiagonal (codePath roles16) = FamilyB.fullMediator := by
  rw [phaseDiagonal_tensor roles16, label_phase_gate]
  rfl

theorem familyA_native_end_to_end (p : SAU.AParameter) :
    pathReduce roles8
      (mediatorOutput (codePath roles8) phaseBranch (Density.basis (0 : Fin 1)).matrix
        (SAU.aInput p).matrix) = (SAU.aOutput p).matrix := by
  rw [phase_mediation, code8_phase_gate]
  change pathReduce roles8
    (QubitGates.cz * (FamilyA.state p.val p.property.1 p.property.2).matrix * QubitGates.czᴴ) = _
  have h : (QubitGates.czChannel.apply (FamilyA.state p.val p.property.1 p.property.2)).matrix =
      QubitGates.cz * (FamilyA.state p.val p.property.1 p.property.2).matrix * QubitGates.czᴴ := by
    change (∑ _ : Fin 1, QubitGates.cz * (FamilyA.state p.val p.property.1 p.property.2).matrix *
      QubitGates.czᴴ) = _
    rw [Fin.sum_univ_one]
  rw [← h]
  rfl

theorem familyB_native_end_to_end (matter : Density (Fin 4)) (p : SAU.BParameter) :
    pathReduce roles16
      (mediatorOutput (codePath roles16) phaseBranch (Density.basis (0 : Fin 1)).matrix
        (SAU.bInput matter p).matrix) = (SAU.bOutput matter p).matrix := by
  rw [phase_mediation, code16_phase_gate]
  change pathReduce roles16
    (FamilyB.fullMediator * (FamilyB.state p.val p.property.1 p.property.2 matter).matrix *
      FamilyB.fullMediatorᴴ) = _
  rw [← FamilyB.fullOutput_physical p.val p.property.1 p.property.2 matter]
  rfl

theorem familyA_target_return (p : SAU.AParameter) :
    negativity (TwoQubit.partialTranspose
      (pathReduce roles8
        (mediatorOutput (codePath roles8) phaseBranch (Density.basis (0 : Fin 1)).matrix
          (SAU.aInput p).matrix))) = |p.val| / 2 := by
  rw [familyA_native_end_to_end]
  exact SAU.a_target p

theorem familyB_target_return (matter : Density (Fin 4)) (p : SAU.BParameter) :
    negativity (TwoQubit.partialTranspose
      (pathReduce roles16
        (mediatorOutput (codePath roles16) phaseBranch (Density.basis (0 : Fin 1)).matrix
          (SAU.bInput matter p).matrix))) = max 0 ((3*p.val-1)/4) := by
  rw [familyB_native_end_to_end]
  exact SAU.b_target matter p

theorem familyA_physical_target (p : SAU.AParameter) :
    negativity (TwoQubit.partialTranspose (physicalPathOutput8 phaseBranch phaseBranch_isometry
      (Density.basis (0 : Fin 1)).matrix (SAU.aInput p).matrix)) = |p.val|/2 := by
  rw [physicalPathOutput8_return, familyA_target_return]

theorem familyB_physical_target (matter : Density (Fin 4)) (p : SAU.BParameter) :
    negativity (TwoQubit.partialTranspose (physicalPathOutput16 phaseBranch phaseBranch_isometry
      (Density.basis (0 : Fin 1)).matrix (SAU.bInput matter p).matrix)) = max 0 ((3*p.val-1)/4) := by
  rw [physicalPathOutput16_return, familyB_target_return]

/-- Both six-field certificates now have an explicit same-code/native return. -/
theorem both_family_certificates (matter : Density (Fin 4)) (ε : ℝ) (hε : ε < 1/4) :
    SAU.Certificate SAU.familyA ε ∧ SAU.Certificate (SAU.familyB matter) ε :=
  ⟨SAU.familyA_certificate ε hε, SAU.familyB_certificate matter ε hε⟩

def endpoint8 : Density (Fin 36) :=
  (SAU.aInput SAU.aOne).encode encoding8 encoding8_isometry
def endpoint16 : Density (Fin 64) :=
  (SAU.bInput (Density.basis (0 : Fin 4)) SAU.bOne).encode encoding16 encoding16_isometry

theorem endpoints_same_carriers :
    endpoint8.matrix = encoded encoding8 (SAU.aInput SAU.aOne).matrix ∧
    endpoint16.matrix = encoded encoding16 (SAU.bInput (Density.basis (0 : Fin 4)) SAU.bOne).matrix :=
  ⟨rfl,rfl⟩

/-- Explicit normalized code/physical inputs instantiate both full native
returns; their negativity is read from the actual returned two-mass output. -/
theorem end_to_end_endpoint_targets :
    negativity (TwoQubit.partialTranspose (physicalPathOutput8 phaseBranch phaseBranch_isometry
      (Density.basis (0 : Fin 1)).matrix (SAU.aInput SAU.aOne).matrix)) = 1/2 ∧
    negativity (TwoQubit.partialTranspose (physicalPathOutput16 phaseBranch phaseBranch_isometry
      (Density.basis (0 : Fin 1)).matrix
      (SAU.bInput (Density.basis (0 : Fin 4)) SAU.bOne).matrix)) = 1/2 := by
  constructor
  · rw [familyA_physical_target]
    change |(1 : ℝ)| / 2 = 1/2
    norm_num
  · rw [familyB_physical_target]
    change max 0 ((3*(1 : ℝ)-1)/4) = 1/2
    norm_num

theorem recombination_physical_word (A : CMatrix (Fin 8) (Fin 8)) :
    run (fun c => physicalChannel encoding8 encoding8_isometry (Recombination.protocol c))
      Recombination.word (encoded encoding8 A) =
        encoded encoding8 (run Recombination.protocol Recombination.word A) :=
  word_return encoding8 encoding8_isometry _ _ A

theorem recombination_logical_word (A : CMatrix (Fin 8) (Fin 8)) :
    run Recombination.protocol Recombination.word A =
      (QubitGates.hadamard Code8.edgeCoefficient * QubitGates.cz) * A *
        (QubitGates.hadamard Code8.edgeCoefficient * QubitGates.cz)ᴴ := by
  change krausMap QubitGates.hChannel.operator (krausMap QubitGates.czChannel.operator A) = _
  unfold QubitGates.hChannel QubitGates.czChannel
  rw [isometry_channel_action, isometry_channel_action, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem recombination_readout (A : CMatrix (Fin 8) (Fin 8)) :
    Matrix.trace (encoded encoding8 QubitGates.zz *
      encoded encoding8
        ((QubitGates.hadamard Code8.edgeCoefficient * QubitGates.cz) * A *
          (QubitGates.hadamard Code8.edgeCoefficient * QubitGates.cz)ᴴ)) =
      Matrix.trace (QubitGates.xg * A) := by
  rw [encoded_pairing encoding8 encoding8_isometry]
  have hc := Matrix.trace_mul_cycle QubitGates.zz
    ((QubitGates.hadamard Code8.edgeCoefficient * QubitGates.cz) * A)
    (QubitGates.hadamard Code8.edgeCoefficient * QubitGates.cz)ᴴ
  have h := QubitGates.ordered_pullback Code8.edgeCoefficient Code8.edgeCoefficient_norm
  calc
    _ = Matrix.trace
        (((QubitGates.hadamard Code8.edgeCoefficient * QubitGates.cz)ᴴ * QubitGates.zz *
          (QubitGates.hadamard Code8.edgeCoefficient * QubitGates.cz)) * A) := by
      simpa only [Matrix.mul_assoc] using hc
    _ = _ := congrArg (fun B => Matrix.trace (B * A)) h

def zzFamily (g : Fin 2) : CMatrix (Fin 2) (Fin 2) :=
  Matrix.diagonal (fun a => if g = a then 1 else -1)

theorem zz_left_wedge : Code8.logicalLeft zzFamily = QubitGates.zz := by
  ext i j
  delta Code8.logicalLeft Code8.bit QubitGates.zz
  fin_cases i <;> fin_cases j <;>
    norm_num [zzFamily, Matrix.diagonal_apply, Fin.ext_iff]

/-- The generated future readout has a literal left-side physical operator;
the two global channel extensions are not mislabeled as wedge-local gates. -/
theorem recombination_local_readout (A : CMatrix (Fin 8) (Fin 8)) :
    Matrix.trace (Code8.liftLeft (Code8.physicalBlock zzFamily) *
      run (fun c => physicalChannel encoding8 encoding8_isometry (Recombination.protocol c))
        Recombination.word (encoded encoding8 A)) = Matrix.trace (QubitGates.xg * A) := by
  rw [recombination_physical_word, code8_left_readout, zz_left_wedge, recombination_logical_word]
  have h := recombination_readout A
  rw [encoded_pairing encoding8 encoding8_isometry] at h
  exact h

theorem familyA_future_physical_readout (p : SAU.AParameter) :
    Matrix.trace (Code8.liftLeft (Code8.physicalBlock zzFamily) *
      run (fun c => physicalChannel encoding8 encoding8_isometry (Recombination.protocol c))
        Recombination.word (encoded encoding8 (SAU.aInput p).matrix)) = (p.val : ℂ) := by
  rw [recombination_local_readout, Matrix.trace_mul_comm]
  change Matrix.trace ((FamilyA.state p.val p.property.1 p.property.2).matrix * QubitGates.xg) = _
  rw [FamilyA.state_matrix, FamilyA.coherence_expectation]

/-! Same-original-fragment record returns. Each code basis preparation selects
the actual whole-mediator branch. Its native diagonal block was proved in
conditional_native_block; the following map takes its ACTUAL complement trace. -/
section IndexedRecords
variable {n : ℕ} {F : Fin n → Type*} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

def codeObserved {L : Type*} (path : L → Path) (σ : ∀ k, Density (F k))
    (θ : Path → ℝ) (U : ∀ k, Path → CMatrix (F k) (F k))
    (S : Finset (Fin n)) (l : L) : CMatrix (Mediation.SevenWitnesses.Kept (F := F) S) (Mediation.SevenWitnesses.Kept (F := F) S) :=
  partialTraceRight
    ((Mediation.UniformIndexedWitnesses.branch θ U (path l) * (Mediation.UniformIndexedWitnesses.mediator σ).matrix * (Mediation.UniformIndexedWitnesses.branch θ U (path l))ᴴ).submatrix
      (Mediation.SevenWitnesses.splitSubsystem (F := F) S).symm (Mediation.SevenWitnesses.splitSubsystem (F := F) S).symm)

theorem codeObserved_return {L : Type*} [Fintype L] [DecidableEq L]
    {D : Type*} (e : Path × D ≃ L) (d : D) (σ : ∀ k, Density (F k))
    (θ : Path → ℝ) (U : ∀ k, Path → CMatrix (F k) (F k))
    (S : Finset (Fin n)) (x : Fin 2 × Fin 2) :
    codeObserved (codePath e) σ θ U S (e (massBits x,d)) =
      Mediation.SevenWitnesses.observedDensityMatrix σ (fun x => θ (massBits x))
        (fun k x => U k (massBits x)) S x := by
  change partialTraceRight
    ((Mediation.UniformIndexedWitnesses.branch θ U ((e.symm (e (massBits x,d))).1) * (Mediation.UniformIndexedWitnesses.mediator σ).matrix *
      (Mediation.UniformIndexedWitnesses.branch θ U ((e.symm (e (massBits x,d))).1))ᴴ).submatrix _ _) = _
  rw [Equiv.symm_apply_apply]
  rfl

def subsetEffect (S : Finset (Fin n))
    (E : CMatrix (Mediation.SevenWitnesses.Kept (F := F) S)
      (Mediation.SevenWitnesses.Kept (F := F) S)) : CMatrix (∀ k, F k) (∀ k, F k) :=
  (E ⊗ₖ (1 : CMatrix (Mediation.SevenWitnesses.Lost (F := F) S)
    (Mediation.SevenWitnesses.Lost (F := F) S))).submatrix
      (Mediation.SevenWitnesses.splitSubsystem (F := F) S)
      (Mediation.SevenWitnesses.splitSubsystem (F := F) S)

theorem subsetEffect_legal (S : Finset (Fin n))
    (E : CMatrix (Mediation.SevenWitnesses.Kept (F := F) S)
      (Mediation.SevenWitnesses.Kept (F := F) S)) (hE : P579.LegalEffect E) :
    P579.LegalEffect (subsetEffect S E) := by
  constructor
  · exact (hE.1.kronecker Matrix.PosSemidef.one).submatrix _
  · have h := (hE.2.kronecker Matrix.PosSemidef.one).submatrix
      (Mediation.SevenWitnesses.splitSubsystem (F := F) S)
    have hs : ((1 - E) ⊗ₖ
        (1 : CMatrix (Mediation.SevenWitnesses.Lost (F := F) S)
          (Mediation.SevenWitnesses.Lost (F := F) S))) = 1 - (E ⊗ₖ 1) := by
      calc
        _ = ((1 : CMatrix (Mediation.SevenWitnesses.Kept (F := F) S)
              (Mediation.SevenWitnesses.Kept (F := F) S)) ⊗ₖ
              (1 : CMatrix (Mediation.SevenWitnesses.Lost (F := F) S)
                (Mediation.SevenWitnesses.Lost (F := F) S))) - (E ⊗ₖ 1) := by
          ext i j
          simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
        _ = _ := by rw [Matrix.one_kronecker_one]
    rw [hs] at h
    change (((1 : CMatrix
        (Mediation.SevenWitnesses.Kept (F := F) S × Mediation.SevenWitnesses.Lost (F := F) S)
        (Mediation.SevenWitnesses.Kept (F := F) S × Mediation.SevenWitnesses.Lost (F := F) S)).submatrix
          (Mediation.SevenWitnesses.splitSubsystem (F := F) S)
          (Mediation.SevenWitnesses.splitSubsystem (F := F) S)) -
        subsetEffect S E).PosSemidef at h
    rw [Matrix.submatrix_one _ (Mediation.SevenWitnesses.splitSubsystem (F := F) S).injective] at h
    exact h

theorem physical_subset_legal {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset (Fin n))
    (E : CMatrix (Mediation.SevenWitnesses.Kept (F := F) S)
      (Mediation.SevenWitnesses.Kept (F := F) S)) (hE : P579.LegalEffect E) :
    P579.LegalEffect ((1 : CMatrix P P) ⊗ₖ subsetEffect S E) := by
  have h := subsetEffect_legal S E hE
  constructor
  · exact Matrix.PosSemidef.one.kronecker h.1
  · have hp : ((1 : CMatrix P P) ⊗ₖ (1 - subsetEffect S E)).PosSemidef :=
      Matrix.PosSemidef.one.kronecker h.2
    have hs : ((1 : CMatrix P P) ⊗ₖ (1 - subsetEffect S E)) =
        1 - ((1 : CMatrix P P) ⊗ₖ subsetEffect S E) := by
      calc
        _ = ((1 : CMatrix P P) ⊗ₖ
              (1 : CMatrix (∀ k, F k) (∀ k, F k))) -
              ((1 : CMatrix P P) ⊗ₖ subsetEffect S E) := by
          ext i j
          simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
        _ = _ := by rw [Matrix.one_kronecker_one]
    rw [hs] at hp
    exact hp

theorem subsetEffect_born (S : Finset (Fin n))
    (E : CMatrix (Mediation.SevenWitnesses.Kept (F := F) S)
      (Mediation.SevenWitnesses.Kept (F := F) S)) (C : CMatrix (∀ k, F k) (∀ k, F k)) :
    Matrix.trace (subsetEffect S E * C) = Matrix.trace
      (E * partialTraceRight (C.submatrix
        (Mediation.SevenWitnesses.splitSubsystem (F := F) S).symm
        (Mediation.SevenWitnesses.splitSubsystem (F := F) S).symm)) := by
  rw [subsetEffect, trace_reindex_pairing, partialTrace_pairing]

theorem physical_subset_born {L P : Type*} [Fintype L] [DecidableEq L]
    [Fintype P] [DecidableEq P] (V : CMatrix P L) (hV : IsEncoding V)
    (path : L → Path) (σ : ∀ k, Density (F k)) (θ : Path → ℝ)
    (U : ∀ k, Path → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (S : Finset (Fin n)) (E : CMatrix (Mediation.SevenWitnesses.Kept (F := F) S)
      (Mediation.SevenWitnesses.Kept (F := F) S)) (l : L) :
    Matrix.trace (((1 : CMatrix P P) ⊗ₖ subsetEffect S E) *
      krausMap (physicalMediation V hV path (Mediation.UniformIndexedWitnesses.branch θ U)
        (Mediation.UniformIndexedWitnesses.branch_isometry θ U hU)).operator
        (encoded V (Density.basis l).matrix ⊗ₖ (Mediation.UniformIndexedWitnesses.mediator σ).matrix)) =
      Matrix.trace (E * codeObserved path σ θ U S l) := by
  rw [physical_conditional_born, subsetEffect_born]
  rfl

def codeEligible {L : Type*} [Fintype L] [DecidableEq L] {D : Type*}
    (e : Path × D ≃ L) (d : D) (m0 : ∀ k, F k)
    (U : ∀ k, Path → CMatrix (F k) (F k)) (S : Finset (Fin n)) (δ : ℝ) : Prop :=
  ∃ E : CMatrix (Mediation.SevenWitnesses.Kept (F := F) S) (Mediation.SevenWitnesses.Kept (F := F) S), P579.LegalEffect E ∧
    Mediation.SevenWitnesses.marginalEffectError E
      (codeObserved (codePath e) (fun k => Density.basis (m0 k)) Mediation.UniformFragmentClassification.phaseTable U S
        (e (0,d)))
      (codeObserved (codePath e) (fun k => Density.basis (m0 k)) Mediation.UniformFragmentClassification.phaseTable U S
        (e (3,d))) ≤ δ

theorem codeEligible_iff {L : Type*} [Fintype L] [DecidableEq L] {D : Type*}
    (e : Path × D ≃ L) (d : D) (m0 : ∀ k, F k)
    (U : ∀ k, Path → CMatrix (F k) (F k)) (S : Finset (Fin n)) (δ : ℝ) :
    codeEligible e d m0 U S δ ↔ Mediation.SevenWitnesses.globalEligible m0 U S δ := by
  have h0 := codeObserved_return e d (fun k => Density.basis (m0 k)) Mediation.UniformFragmentClassification.phaseTable U S (0,0)
  have h1 := codeObserved_return e d (fun k => Density.basis (m0 k)) Mediation.UniformFragmentClassification.phaseTable U S (1,1)
  change codeObserved _ _ _ _ S (e (0,d)) = _ at h0
  change codeObserved _ _ _ _ S (e (3,d)) = _ at h1
  delta codeEligible Mediation.SevenWitnesses.globalEligible
  rw [h0, h1]
  rfl

def codeFeasible {L : Type*} [Fintype L] [DecidableEq L] {D : Type*}
    (e : Path × D ≃ L) (d : D) (m0 : ∀ k, F k)
    (U : ∀ k, Path → CMatrix (F k) (F k)) (δ : ℝ) (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin n), Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    ∀ i, codeEligible e d m0 U (B i) δ

theorem codeFeasible_iff {L : Type*} [Fintype L] [DecidableEq L] {D : Type*}
    (e : Path × D ≃ L) (d : D) (m0 : ∀ k, F k)
    (U : ∀ k, Path → CMatrix (F k) (F k)) (δ : ℝ) (m : ℕ) :
    codeFeasible e d m0 U δ m ↔ Mediation.SevenWitnesses.globalFeasible m0 U δ m := by
  constructor
  · rintro ⟨B,hd,he⟩
    exact ⟨B,hd,fun i => (codeEligible_iff e d m0 U (B i) δ).mp (he i)⟩
  · rintro ⟨B,hd,he⟩
    exact ⟨B,hd,fun i => (codeEligible_iff e d m0 U (B i) δ).mpr (he i)⟩

end IndexedRecords

/-! The two nonuniform controls keep their ORIGINAL scalar and mixed-qubit
mediators. These are independent sources, not purifications of one another. -/
def coherentPathBranch (x : Path) : CMatrix (Fin 1) (Fin 1) :=
  Mediation.SevenWitnesses.coherentBranch (massBits.symm x)
def pauliPathBranch (x : Path) : CMatrix (Fin 2) (Fin 2) :=
  Mediation.Classification.pauliBranch (massBits.symm x)

theorem coherentPath_isometry (x : Path) : IsEncoding (coherentPathBranch x) :=
  (Mediation.SevenWitnesses.coherentBranch_twoSided (massBits.symm x)).1
theorem pauliPath_isometry (x : Path) : IsEncoding (pauliPathBranch x) :=
  Mediation.Classification.pauliBranch_isometry (massBits.symm x)

theorem coherentPath_gram (x y : Path) :
    Mediation.ControlledSchur.gram Mediation.SevenWitnesses.coherentEnvironment.matrix
      coherentPathBranch x y = 1 := by
  exact congrArg
    (fun B : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) => B (massBits.symm x) (massBits.symm y))
    Mediation.SevenWitnesses.coherent_gram

theorem pauliPath_gram (x y : Path) :
    Mediation.ControlledSchur.gram Mediation.Classification.mixedEnvironment.matrix
      pauliPathBranch x y = if x = y then 1 else 0 := by
  have h := congrArg
    (fun B : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) => B (massBits.symm x) (massBits.symm y))
    Mediation.Classification.pauli_gram
  change Mediation.ControlledSchur.gram Mediation.Classification.mixedEnvironment.matrix
    pauliPathBranch x y = (1 : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2))
      (massBits.symm x) (massBits.symm y) at h
  simpa only [Matrix.one_apply, massBits.symm.injective.eq_iff] using h

def pathPinch (A : CMatrix Path Path) : CMatrix Path Path := fun x y => if x = y then A x y else 0

theorem coherent_full_code_return {L : Type*} [Fintype L] [DecidableEq L]
    (path : L → Path) (A : CMatrix L L) :
    mediatorOutput path coherentPathBranch Mediation.SevenWitnesses.coherentEnvironment.matrix A = A := by
  ext i j
  rw [mediatorOutput_entry, coherentPath_gram, one_mul]

theorem pauli_full_code_return {L : Type*} [Fintype L] [DecidableEq L]
    (path : L → Path) (A : CMatrix L L) :
    mediatorOutput path pauliPathBranch Mediation.Classification.mixedEnvironment.matrix A =
      fun i j => if path i = path j then A i j else 0 := by
  ext i j
  rw [mediatorOutput_entry, pauliPath_gram]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem coherent_both_code_return (A : CMatrix (Fin 8) (Fin 8)) (B : CMatrix (Fin 16) (Fin 16)) :
    mediatorOutput (codePath roles8) coherentPathBranch Mediation.SevenWitnesses.coherentEnvironment.matrix A = A ∧
    mediatorOutput (codePath roles16) coherentPathBranch Mediation.SevenWitnesses.coherentEnvironment.matrix B = B :=
  ⟨coherent_full_code_return _ _, coherent_full_code_return _ _⟩

theorem pauli_reduced_code_return {L D : Type*} [Fintype L] [DecidableEq L] [Fintype D]
    (e : Path × D ≃ L) (A : CMatrix L L) :
    pathReduce e (mediatorOutput (codePath e) pauliPathBranch
      Mediation.Classification.mixedEnvironment.matrix A) = pathPinch (pathReduce e A) := by
  rw [pathReduce_mediation]
  ext x y
  change Mediation.ControlledSchur.gram Mediation.Classification.mixedEnvironment.matrix
    pauliPathBranch x y * pathReduce e A x y = _
  rw [pauliPath_gram]
  by_cases h : x = y <;> simp only [pathPinch, h, ite_true, ite_false, one_mul, zero_mul]

theorem equal_state_effect_error {M : Type*} [Fintype M] [DecidableEq M]
    (σ : Density M) (E : CMatrix M M) :
    Mediation.SevenWitnesses.marginalEffectError E σ.matrix σ.matrix = 1/2 := by
  change ((Matrix.trace ((1-E) * σ.matrix)).re + (Matrix.trace (E*σ.matrix)).re)/2 = 1/2
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, σ.trace_one]
  norm_num <;> ring

theorem coherent_record_error (x y : Path) (E : CMatrix (Fin 1) (Fin 1)) :
    Mediation.SevenWitnesses.marginalEffectError E
      (coherentPathBranch x * Mediation.SevenWitnesses.coherentEnvironment.matrix * (coherentPathBranch x)ᴴ)
      (coherentPathBranch y * Mediation.SevenWitnesses.coherentEnvironment.matrix * (coherentPathBranch y)ᴴ) = 1/2 := by
  have hx := Mediation.SevenWitnesses.coherentConditional_matrix (massBits.symm x)
  have hy := Mediation.SevenWitnesses.coherentConditional_matrix (massBits.symm y)
  change coherentPathBranch x * Mediation.SevenWitnesses.coherentEnvironment.matrix * (coherentPathBranch x)ᴴ = _ at hx
  change coherentPathBranch y * Mediation.SevenWitnesses.coherentEnvironment.matrix * (coherentPathBranch y)ᴴ = _ at hy
  rw [hx,hy]
  exact equal_state_effect_error _ E

theorem pauli_record_error (x y : Path) (E : CMatrix (Fin 2) (Fin 2)) :
    Mediation.SevenWitnesses.marginalEffectError E
      (pauliPathBranch x * Mediation.Classification.mixedEnvironment.matrix * (pauliPathBranch x)ᴴ)
      (pauliPathBranch y * Mediation.Classification.mixedEnvironment.matrix * (pauliPathBranch y)ᴴ) = 1/2 := by
  have hx := Mediation.Classification.pauliConditional_matrix (massBits.symm x)
  have hy := Mediation.Classification.pauliConditional_matrix (massBits.symm y)
  change pauliPathBranch x * Mediation.Classification.mixedEnvironment.matrix * (pauliPathBranch x)ᴴ = _ at hx
  change pauliPathBranch y * Mediation.Classification.mixedEnvironment.matrix * (pauliPathBranch y)ᴴ = _ at hy
  rw [hx,hy]
  exact equal_state_effect_error _ E

theorem pauli_local_protocol_return (A : CMatrix Path Path) :
    (Mediation.SevenWitnesses.twoPartyAction Mediation.SevenWitnesses.localComputational
      Mediation.SevenWitnesses.localComputational (A.submatrix massBits massBits)).submatrix
        massBits.symm massBits.symm = pathPinch A := by
  rw [Mediation.SevenWitnesses.computational_local_protocol]
  ext x y
  change (if massBits.symm x = massBits.symm y then
    A (massBits (massBits.symm x)) (massBits (massBits.symm y)) else 0) = _
  simp only [Equiv.apply_symm_apply, massBits.symm.injective.eq_iff, pathPinch]

theorem coherent_local_protocol_return (A : CMatrix Path Path) :
    (Mediation.SevenWitnesses.twoPartyAction Mediation.SevenWitnesses.localIdentity
      Mediation.SevenWitnesses.localIdentity (A.submatrix massBits massBits)).submatrix
        massBits.symm massBits.symm = A := by
  rw [Mediation.SevenWitnesses.identity_local_protocol]
  ext x y
  exact congrArg₂ (fun i j => A i j) (massBits.apply_symm_apply x) (massBits.apply_symm_apply y)

def codeOneFragmentFeasible {L D M : Type*} [Fintype L] [DecidableEq L]
    [Fintype M] [DecidableEq M] (e : Path × D ≃ L) (d : D)
    (σ : Density M) (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (δ : ℝ) (m : ℕ) : Prop :=
  Mediation.SevenWitnesses.oneFragmentFeasible
    (conditionalDensity (codePath e) σ U hU (e (0,d)))
    (conditionalDensity (codePath e) σ U hU (e (3,d))) δ m

theorem coherent_code_zero_packing {L D : Type*} [Fintype L] [DecidableEq L]
    (e : Path × D ≃ L) (d : D) (δ : ℝ) (hδ : δ < 1/2) (m : ℕ) :
    codeOneFragmentFeasible e d Mediation.SevenWitnesses.coherentEnvironment
      coherentPathBranch coherentPath_isometry δ m ↔ m ≤ 0 := by
  change Mediation.SevenWitnesses.oneFragmentFeasible
    (Mediation.SevenWitnesses.coherentConditional (massBits.symm ((e.symm (e (0,d))).1)))
    (Mediation.SevenWitnesses.coherentConditional (massBits.symm ((e.symm (e (3,d))).1))) δ m ↔ m ≤ 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Mediation.SevenWitnesses.coherent_global_maximum δ hδ m

/-- Matrix return of the actual mixed-qubit conditional, without expanding
the dependent proof fields of the normalized Density constructor. -/
theorem pauliPath_conditional_matrix (x : Path) :
    pauliPathBranch x * Mediation.Classification.mixedEnvironment.matrix *
      (pauliPathBranch x)ᴴ = Mediation.Classification.mixedEnvironment.matrix := by
  change (Mediation.Classification.pauliConditional (massBits.symm x)).matrix = _
  exact Mediation.Classification.pauliConditional_matrix _

theorem pauli_code_zero_packing {L D : Type*} [Fintype L] [DecidableEq L]
    (e : Path × D ≃ L) (d : D) (δ : ℝ) (hδ : δ < 1/2) (m : ℕ) :
    codeOneFragmentFeasible e d Mediation.Classification.mixedEnvironment
      pauliPathBranch pauliPath_isometry δ m ↔ m ≤ 0 := by
  unfold codeOneFragmentFeasible
  apply Mediation.SevenWitnesses.equal_oneFragment_global_maximum _ _ _ hδ m
  rw [conditionalDensity_matrix, conditionalDensity_matrix]
  exact (pauliPath_conditional_matrix _).trans (pauliPath_conditional_matrix _).symm

theorem control_both_code_zero_packings (b : Fin 2) (ab : Fin 4)
    (δ : ℝ) (hδ : δ < 1/2) (m : ℕ) :
    (codeOneFragmentFeasible roles8 b Mediation.SevenWitnesses.coherentEnvironment
      coherentPathBranch coherentPath_isometry δ m ↔ m ≤ 0) ∧
    (codeOneFragmentFeasible roles16 ab Mediation.SevenWitnesses.coherentEnvironment
      coherentPathBranch coherentPath_isometry δ m ↔ m ≤ 0) ∧
    (codeOneFragmentFeasible roles8 b Mediation.Classification.mixedEnvironment
      pauliPathBranch pauliPath_isometry δ m ↔ m ≤ 0) ∧
    (codeOneFragmentFeasible roles16 ab Mediation.Classification.mixedEnvironment
      pauliPathBranch pauliPath_isometry δ m ↔ m ≤ 0) :=
  ⟨coherent_code_zero_packing roles8 b δ hδ m, coherent_code_zero_packing roles16 ab δ hδ m,
    pauli_code_zero_packing roles8 b δ hδ m, pauli_code_zero_packing roles16 ab δ hδ m⟩

section UniformRows
variable {n R : ℕ} {r δ ν β : ℝ} {ent : Mediation.SevenWitnesses.EntTag} {spin : Mediation.SevenWitnesses.SpinTag}

/-- Existing records are proved OUTPUTS of the accepted seven constructions;
this theorem adds a new code-path return, rather than assuming it as a field. -/
theorem uniform_both_code_packings (w : Mediation.SevenWitnesses.UniformRecord n r δ R ν β ent spin)
    (b : Fin 2) (ab : Fin 4) (m : ℕ) :
    (codeFeasible roles8 b w.reference w.unitary δ m ↔ m ≤ R) ∧
      (codeFeasible roles16 ab w.reference w.unitary δ m ↔ m ≤ R) := by
  exact ⟨(codeFeasible_iff roles8 b w.reference w.unitary δ m).trans (w.globalMaximum m),
    (codeFeasible_iff roles16 ab w.reference w.unitary δ m).trans (w.globalMaximum m)⟩

def plusPath : CMatrix Path Path := Mediation.CHSH.plusState.submatrix Mediation.UniformFragmentClassification.flat.symm Mediation.UniformFragmentClassification.flat.symm

def plusDensity : Density Path :=
  (Density.pure Mediation.CHSH.plusKet Mediation.CHSH.plusKet_normalized).reindex
    Mediation.UniformFragmentClassification.flat

theorem plusDensity_matrix : plusDensity.matrix = plusPath := rfl

def uniformInput8 (b : Density (Fin 2)) : Density (Fin 8) := (plusDensity.tensor b).reindex roles8
def uniformInput16 (ab : Density (Fin 4)) : Density (Fin 16) := (plusDensity.tensor ab).reindex roles16

theorem uniformInput8_matrix (b : Density (Fin 2)) :
    (uniformInput8 b).matrix = ((plusPath ⊗ₖ b.matrix).submatrix roles8.symm roles8.symm) := rfl

theorem uniformInput16_matrix (ab : Density (Fin 4)) :
    (uniformInput16 ab).matrix = ((plusPath ⊗ₖ ab.matrix).submatrix roles16.symm roles16.symm) := rfl

theorem indexed_flat_output {n : ℕ} {F : Fin n → Type*}
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    (m0 : ∀ k, F k) (U : ∀ k, Path → CMatrix (F k) (F k)) :
    Mediation.ControlledSchur.schur (Mediation.UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k)) Mediation.UniformFragmentClassification.phaseTable U) plusPath =
      Mediation.UniformFragmentClassification.flatOutput m0 U := by
  ext i j
  have hg := congrArg (fun B : CMatrix Path Path => B i j) (Mediation.UniformFragmentClassification.native_kernel_flat m0 U)
  have hp := congrArg
    (fun B : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) => B (Mediation.UniformFragmentClassification.flat.symm i) (Mediation.UniformFragmentClassification.flat.symm j))
    (Mediation.ControlledSchur.partial_trace_schur
      (Mediation.UniformIndexedWitnesses.branch (fun x => Mediation.UniformFragmentClassification.phaseTable (Mediation.UniformFragmentClassification.flat x)) (fun k x => U k (Mediation.UniformFragmentClassification.flat x)))
      Mediation.CHSH.plusState (Mediation.UniformIndexedWitnesses.mediator (fun k => Density.basis (m0 k))).matrix)
  change Mediation.UniformFragmentClassification.nativeOutput m0 U (Mediation.UniformFragmentClassification.flat.symm i) (Mediation.UniformFragmentClassification.flat.symm j) =
    Mediation.UniformFragmentClassification.nativeGram m0 U (Mediation.UniformFragmentClassification.flat.symm i) (Mediation.UniformFragmentClassification.flat.symm j) *
      Mediation.CHSH.plusState (Mediation.UniformFragmentClassification.flat.symm i) (Mediation.UniformFragmentClassification.flat.symm j) at hp
  change Mediation.UniformFragmentClassification.nativeGram m0 U (Mediation.UniformFragmentClassification.flat.symm i) (Mediation.UniformFragmentClassification.flat.symm j) =
    Mediation.UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k)) Mediation.UniformFragmentClassification.phaseTable U i j at hg
  change Mediation.UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k)) Mediation.UniformFragmentClassification.phaseTable U i j *
    Mediation.CHSH.plusState (Mediation.UniformFragmentClassification.flat.symm i) (Mediation.UniformFragmentClassification.flat.symm j) = _
  rw [← hg]
  exact hp.symm

theorem uniform_both_code_outputs (w : Mediation.SevenWitnesses.UniformRecord n r δ R ν β ent spin)
    (b : Density (Fin 2)) (ab : Density (Fin 4)) :
    pathReduce roles8
      (mediatorOutput (codePath roles8) (Mediation.UniformIndexedWitnesses.branch Mediation.UniformFragmentClassification.phaseTable w.unitary)
        (Mediation.UniformIndexedWitnesses.mediator (fun k => Density.basis (w.reference k))).matrix
        ((plusPath ⊗ₖ b.matrix).submatrix roles8.symm roles8.symm)) =
      Mediation.UniformPhase.state (r^n) (Mediation.UniformPhase.phase Real.pi) ∧
    pathReduce roles16
      (mediatorOutput (codePath roles16) (Mediation.UniformIndexedWitnesses.branch Mediation.UniformFragmentClassification.phaseTable w.unitary)
        (Mediation.UniformIndexedWitnesses.mediator (fun k => Density.basis (w.reference k))).matrix
        ((plusPath ⊗ₖ ab.matrix).submatrix roles16.symm roles16.symm)) =
      Mediation.UniformPhase.state (r^n) (Mediation.UniformPhase.phase Real.pi) := by
  constructor
  · rw [pathReduce_mediation, pathReduce_tensor]
    exact (indexed_flat_output w.reference w.unitary).trans w.flatOutputReturn
  · rw [pathReduce_mediation, pathReduce_tensor]
    exact (indexed_flat_output w.reference w.unitary).trans w.flatOutputReturn

theorem uniform_both_physical_outputs (w : Mediation.SevenWitnesses.UniformRecord n r δ R ν β ent spin)
    (b : Density (Fin 2)) (ab : Density (Fin 4)) :
    physicalPathOutput8
      (Mediation.UniformIndexedWitnesses.branch Mediation.UniformFragmentClassification.phaseTable w.unitary)
      (Mediation.UniformIndexedWitnesses.branch_isometry _ _ (fun k x => (w.twoSided k x).1))
      (Mediation.UniformIndexedWitnesses.mediator (fun k => Density.basis (w.reference k))).matrix
      (uniformInput8 b).matrix = Mediation.UniformPhase.state (r^n) (Mediation.UniformPhase.phase Real.pi) ∧
    physicalPathOutput16
      (Mediation.UniformIndexedWitnesses.branch Mediation.UniformFragmentClassification.phaseTable w.unitary)
      (Mediation.UniformIndexedWitnesses.branch_isometry _ _ (fun k x => (w.twoSided k x).1))
      (Mediation.UniformIndexedWitnesses.mediator (fun k => Density.basis (w.reference k))).matrix
      (uniformInput16 ab).matrix = Mediation.UniformPhase.state (r^n) (Mediation.UniformPhase.phase Real.pi) := by
  constructor
  · rw [physicalPathOutput8_return, uniformInput8_matrix]
    exact (uniform_both_code_outputs w b ab).1
  · rw [physicalPathOutput16_return, uniformInput16_matrix]
    exact (uniform_both_code_outputs w b ab).2

def UniformBothCodes (w : Mediation.SevenWitnesses.UniformRecord n r δ R ν β ent spin) : Prop :=
  (∀ (b : Fin 2) (ab : Fin 4) (m : ℕ),
    (codeFeasible roles8 b w.reference w.unitary δ m ↔ m ≤ R) ∧
      (codeFeasible roles16 ab w.reference w.unitary δ m ↔ m ≤ R)) ∧
  ∀ (b : Density (Fin 2)) (ab : Density (Fin 4)),
    pathReduce roles8
      (mediatorOutput (codePath roles8) (Mediation.UniformIndexedWitnesses.branch Mediation.UniformFragmentClassification.phaseTable w.unitary)
        (Mediation.UniformIndexedWitnesses.mediator (fun k => Density.basis (w.reference k))).matrix
        ((plusPath ⊗ₖ b.matrix).submatrix roles8.symm roles8.symm)) =
      Mediation.UniformPhase.state (r^n) (Mediation.UniformPhase.phase Real.pi) ∧
    pathReduce roles16
      (mediatorOutput (codePath roles16) (Mediation.UniformIndexedWitnesses.branch Mediation.UniformFragmentClassification.phaseTable w.unitary)
        (Mediation.UniformIndexedWitnesses.mediator (fun k => Density.basis (w.reference k))).matrix
        ((plusPath ⊗ₖ ab.matrix).submatrix roles16.symm roles16.symm)) =
      Mediation.UniformPhase.state (r^n) (Mediation.UniformPhase.phase Real.pi)

theorem uniform_both_codes (w : Mediation.SevenWitnesses.UniformRecord n r δ R ν β ent spin) :
    UniformBothCodes w := ⟨uniform_both_code_packings w, uniform_both_code_outputs w⟩

theorem uniform_code_witness
    (h : Nonempty (Mediation.SevenWitnesses.UniformRecord n r δ R ν β ent spin)) :
    ∃ w : Mediation.SevenWitnesses.UniformRecord n r δ R ν β ent spin, UniformBothCodes w := by
  obtain ⟨w⟩ := h
  exact ⟨w,uniform_both_codes w⟩

end UniformRows

/-- Each actual frozen uniform source, rather than an assumed record provider,
now has both-code output and maximal-packing return. The two controls above
have separate original-M channel, protocol and record-error returns. -/
theorem five_constructed_uniform_code_witnesses :
    (∃ w : Mediation.SevenWitnesses.UniformRecord 1 (1/2) (1/100) 0 (1/8) (Real.sqrt 2) .ent .localBound,
      UniformBothCodes w) ∧
    (∃ w : Mediation.SevenWitnesses.UniformRecord 1 (4/5) (1/100) 0 (7/20) (8*Real.sqrt 2/5) .ent .violation,
      UniformBothCodes w) ∧
    (∃ w : Mediation.SevenWitnesses.UniformRecord 11 (9/10) (1/100) 0 0 (2*Real.sqrt 2*(9/10)^11) .sep .localBound,
      UniformBothCodes w) ∧
    (∃ w : Mediation.SevenWitnesses.UniformRecord 11 (9/10) (1/20) 1 0 (2*Real.sqrt 2*(9/10)^11) .sep .localBound,
      UniformBothCodes w) ∧
    (∃ w : Mediation.SevenWitnesses.UniformRecord 22 (9/10) (1/20) 2 0 (2*Real.sqrt 2*(9/10)^22) .sep .localBound,
      UniformBothCodes w) :=
  ⟨uniform_code_witness Mediation.SevenWitnesses.row1_ent_no_spin_violation,
    uniform_code_witness Mediation.SevenWitnesses.row2_ent_spin_violation,
    uniform_code_witness Mediation.SevenWitnesses.row5_sep_strict_no_record,
    uniform_code_witness Mediation.SevenWitnesses.row6_sep_single_record,
    uniform_code_witness Mediation.SevenWitnesses.row7_sep_redundant_record⟩

/-- The existential sources are actually discharged by the accepted original
seven constructions, not supplied as new target-bearing assumptions. -/
theorem seven_parent_outputs_available :
    Nonempty (Mediation.SevenWitnesses.UniformRecord 1 (1/2) (1/100) 0 (1/8) (Real.sqrt 2) .ent .localBound) ∧
    Nonempty (Mediation.SevenWitnesses.UniformRecord 1 (4/5) (1/100) 0 (7/20) (8*Real.sqrt 2/5) .ent .violation) ∧
    Nonempty Mediation.SevenWitnesses.CoherentRecord ∧ Nonempty Mediation.SevenWitnesses.MixedPauliRecord ∧
    Nonempty (Mediation.SevenWitnesses.UniformRecord 11 (9/10) (1/100) 0 0 (2*Real.sqrt 2*(9/10)^11) .sep .localBound) ∧
    Nonempty (Mediation.SevenWitnesses.UniformRecord 11 (9/10) (1/20) 1 0 (2*Real.sqrt 2*(9/10)^11) .sep .localBound) ∧
    Nonempty (Mediation.SevenWitnesses.UniformRecord 22 (9/10) (1/20) 2 0 (2*Real.sqrt 2*(9/10)^22) .sep .localBound) :=
  Mediation.SevenWitnesses.seven_frozen_source_constructions

end SixBirdsQGGR.Integration.CodeMediation

#print axioms SixBirdsQGGR.Integration.CodeMediation.roles8_coordinates
#print axioms SixBirdsQGGR.Integration.CodeMediation.roles16_original
#print axioms SixBirdsQGGR.Integration.CodeMediation.code8_left_readout
#print axioms SixBirdsQGGR.Integration.CodeMediation.code8_right_readout
#print axioms SixBirdsQGGR.Integration.CodeMediation.code16_left_readout
#print axioms SixBirdsQGGR.Integration.CodeMediation.code16_right_readout
#print axioms SixBirdsQGGR.Integration.CodeMediation.code8_native_return
#print axioms SixBirdsQGGR.Integration.CodeMediation.code16_native_return
#print axioms SixBirdsQGGR.Integration.CodeMediation.code8_physical_return
#print axioms SixBirdsQGGR.Integration.CodeMediation.code16_physical_return
#print axioms SixBirdsQGGR.Integration.CodeMediation.phaseSign_exponential
#print axioms SixBirdsQGGR.Integration.CodeMediation.familyA_physical_target
#print axioms SixBirdsQGGR.Integration.CodeMediation.familyB_physical_target
#print axioms SixBirdsQGGR.Integration.CodeMediation.both_family_certificates
#print axioms SixBirdsQGGR.Integration.CodeMediation.end_to_end_endpoint_targets
#print axioms SixBirdsQGGR.Integration.CodeMediation.recombination_local_readout
#print axioms SixBirdsQGGR.Integration.CodeMediation.familyA_future_physical_readout
#print axioms SixBirdsQGGR.Integration.CodeMediation.physical_subset_legal
#print axioms SixBirdsQGGR.Integration.CodeMediation.physical_subset_born
#print axioms SixBirdsQGGR.Integration.CodeMediation.codeFeasible_iff
#print axioms SixBirdsQGGR.Integration.CodeMediation.coherent_both_code_return
#print axioms SixBirdsQGGR.Integration.CodeMediation.pauli_reduced_code_return
#print axioms SixBirdsQGGR.Integration.CodeMediation.coherent_record_error
#print axioms SixBirdsQGGR.Integration.CodeMediation.pauli_record_error
#print axioms SixBirdsQGGR.Integration.CodeMediation.pauli_local_protocol_return
#print axioms SixBirdsQGGR.Integration.CodeMediation.coherent_local_protocol_return
#print axioms SixBirdsQGGR.Integration.CodeMediation.control_both_code_zero_packings
#print axioms SixBirdsQGGR.Integration.CodeMediation.uniform_both_physical_outputs
#print axioms SixBirdsQGGR.Integration.CodeMediation.five_constructed_uniform_code_witnesses
