import SixBirdsQGGR.Verdict.CoherentJournal.QuantumSixStateTemporalSignal
import SixBirdsQGGR.Foundation.PartialTraceTransport

/-! The native GIE signal on the original common six-state preparation,
using the actual terminal and the intrinsic partial-transpose negativity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1500
open scoped Matrix Kronecker ComplexOrder Classical BigOperators

namespace SixBirdsQGGR.Verdict.QuantumSixStateNativeSignal
open Mediation FixedMediatorWords ProcessEmbedding ConcreteSemantics
open NativeFullPreparationRecord (perm perm_entry perm_mul perm_valid perm_conjugation pathCnot)
open QuantumSixStatePopulation (M layout matter receiver receiver_unitary)
open QuantumSixStateTerminal (Joint bmPermutation prefixPermutation terminal_return)
open QuantumSixStateCore (core point alphabet nativeWord)
open ArbitraryBranchNativeSynthesis (abPermutation)

private def flip (b : Qubit) : Equiv.Perm M :=
  layout.trans ((Equiv.prodCongr (if b = 0 then Equiv.refl Qubit else Equiv.swap 0 1)
    (Equiv.refl (Fin 3))).trans layout.symm)

private theorem bm_apply (a b : Qubit) (m : M) :
    bmPermutation ((a,b),m) = ((a,b), flip b m) := by
  fin_cases a <;> fin_cases b <;> fin_cases m <;> decide

private def bmBranch (i : Path) : CMatrix M M := perm (flip i.2)

theorem bm_controlled : perm bmPermutation = ControlledSchur.controlled bmBranch := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  rw [perm_entry, bm_apply]
  change (if ((a,b),m)=((c,d),flip d n) then (1 : ℂ) else 0) =
    if (a,b)=(c,d) then perm (flip b) m n else 0
  rw [perm_entry]
  by_cases h : (a,b) = (c,d)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp
  · have hx : ((a,b),m) ≠ ((c,d),flip d n) := fun h' => h (congrArg Prod.fst h')
    rw [if_neg hx, if_neg h]

private theorem matter_entry (a b c d : Qubit) :
    matter.matrix (a,b) (c,d) =
      (if a=c then (1/2 : ℂ) else 49/100) * (if b=d then (if b=0 then 99/100 else 1/100) else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [matter, Density.tensor, Density.mix, Classification.plusDensity,
      Classification.mixedEnvironment, Density.basis_matrix, Matrix.kroneckerMap_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply,
      Complex.real_smul, smul_eq_mul]

/-- The actual first gate preserves the AB marginal for the fixed mixed
matter and every trace-one source on the actual mediator. -/
theorem bm_preserves_marginal (ρ : Density M) :
    partialTraceRight (perm bmPermutation * (matter.matrix ⊗ₖ ρ.matrix) *
      (perm bmPermutation)ᴴ) = matter.matrix := by
  rw [bm_controlled, ControlledSchur.partial_trace_schur]
  ext ⟨a,b⟩ ⟨c,d⟩
  change ControlledSchur.gram ρ.matrix bmBranch (a,b) (c,d) * matter.matrix (a,b) (c,d) = _
  by_cases h : b=d
  · subst d
    have hgram : ControlledSchur.gram ρ.matrix bmBranch (a,b) (c,b) = 1 :=
      ControlledSchur.gram_diagonal ρ bmBranch (fun i => perm_valid (flip i.2)) (a,b)
    rw [hgram, one_mul]
  · rw [matter_entry]
    simp [h]

def abMatrix : CMatrix Path Path := perm pathCnot

private theorem ab_tensor :
    perm (abPermutation (M := M)) = abMatrix ⊗ₖ (1 : CMatrix M M) := by
  ext ⟨a,m⟩ ⟨b,n⟩
  change perm (abPermutation (M := M)) (a,m) (b,n) = perm pathCnot a b * (1 : CMatrix M M) m n
  rw [perm_entry, perm_entry]
  change (if (a,m)=(pathCnot b,n) then (1 : ℂ) else 0) =
    (if a=pathCnot b then 1 else 0) * (1 : CMatrix M M) m n
  by_cases ha : a=pathCnot b <;> by_cases hm : m=n <;>
    simp [Prod.mk.injEq, ha, hm, Matrix.one_apply]

/-- The late product operator follows from the four actual borrowed-bit
letters and the receiver, with the first B–mediator gate still present. -/
theorem native_terminal_factor :
    circuit alphabet nativeWord = (abMatrix ⊗ₖ receiver) * perm bmPermutation := by
  rw [QuantumSixStateCore.native_word_return, terminal_return, prefixPermutation, ← perm_mul, ← Matrix.mul_assoc,
    ab_tensor, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The frozen native AB readout on the entire fixed-matter preparation slice. -/
theorem native_marginal_return (ρ : Density M) :
    (FrozenCarrier.nativeOutput core {point with mediator := ρ}).marginalRight.matrix =
      abMatrix * matter.matrix * abMatrixᴴ := by
  change partialTraceRight (circuit alphabet nativeWord * (matter.matrix ⊗ₖ ρ.matrix) *
    (circuit alphabet nativeWord)ᴴ) = _
  rw [native_terminal_factor]
  let U := abMatrix ⊗ₖ receiver
  let V := perm bmPermutation
  let Y := matter.matrix ⊗ₖ ρ.matrix
  change partialTraceRight ((U * V) * Y * (U * V)ᴴ) = _
  have h : (U * V) * Y * (U * V)ᴴ = U * (V * Y * Vᴴ) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h]
  change partialTraceRight ((abMatrix ⊗ₖ receiver) * (V * Y * Vᴴ) *
    (abMatrix ⊗ₖ receiver)ᴴ) = _
  rw [partialTraceRight_local_isometry abMatrix receiver receiver_unitary, bm_preserves_marginal]

def nativeMatter : CMatrix Path Path := fun i j =>
  if i.1=i.2 ∧ j.1=j.2 then if i=j then 99/200 else 4851/10000
  else if i.1≠i.2 ∧ j.1≠j.2 then if i=j then 1/200 else 49/10000
  else 0

private theorem native_matter_matrix :
    abMatrix * matter.matrix * abMatrixᴴ = nativeMatter := by
  rw [abMatrix, perm_conjugation]
  ext ⟨a,b⟩ ⟨c,d⟩
  change matter.matrix (a,NativeFullPreparationRecord.xor a b) (c,NativeFullPreparationRecord.xor c d) =
    nativeMatter (a,b) (c,d)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [matter_entry, nativeMatter, NativeFullPreparationRecord.xor]

theorem actual_native_matrix (ρ : Density M) :
    (FrozenCarrier.nativeOutput core {point with mediator := ρ}).marginalRight.matrix =
      nativeMatter :=
  (native_marginal_return ρ).trans native_matter_matrix

def ptEigenvalues (i : Path) : ℝ :=
  if i=(0,0) then 4999/10000 else if i=(1,0) then -(4801/10000) else 4901/10000

private def basis : CMatrix Path Path := fun i j =>
  if (i.1=i.2 ↔ j.1=j.2) then P2574.hadamard i.1 j.1 else 0

private theorem basis_valid : IsEncoding basis := by
  change basisᴴ * basis = 1
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [basis, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, P2574.hadamard, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [P2574.hadamardCoefficient_sq]

private theorem pt_diagonalized :
    Classification.partialTranspose nativeMatter =
      basis * Matrix.diagonal (fun i => (ptEigenvalues i : ℂ)) * basisᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [Classification.partialTranspose, nativeMatter, basis, ptEigenvalues, Matrix.mul_diagonal,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      P2574.hadamard, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
    nlinarith [P2574.hadamardCoefficient_sq]

def negativeMode (i : Path) : ℂ :=
  if i=(0,1) then 1 else if i=(1,0) then -1 else 0

/-- The actual odd Bell direction is a nonzero eigenvector of the
point output's partial transpose at the exact negative eigenvalue. -/
theorem actual_negative_eigenpair :
    negativeMode ≠ 0 ∧
    Classification.partialTranspose (FrozenCarrier.nativeOutput core point).marginalRight.matrix *ᵥ
      negativeMode = (-(4801/10000) : ℂ) • negativeMode := by
  constructor
  · intro hz
    have h := congrFun hz ((0,1) : Path)
    norm_num [negativeMode] at h
  · rw [show (FrozenCarrier.nativeOutput core point).marginalRight.matrix = nativeMatter from
      actual_native_matrix point.mediator]
    funext ⟨a,b⟩
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Classification.partialTranspose, nativeMatter, negativeMode, smul_eq_mul]

theorem actual_native_negativity :
    negativity (Classification.partialTranspose (FrozenCarrier.nativeOutput core point).marginalRight.matrix) =
      4801/10000 := by
  rw [show (FrozenCarrier.nativeOutput core point).marginalRight.matrix = nativeMatter from
    actual_native_matrix point.mediator]
  let T := Classification.partialTranspose nativeMatter
  have hT : T.IsHermitian := by
    change Tᴴ = T
    rw [show T = _ from pt_diagonalized, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have real_diag : (star (fun i => (ptEigenvalues i : ℂ))) = fun i => (ptEigenvalues i : ℂ) := by
      funext i
      simp [Pi.star_apply]
    rw [real_diag, Matrix.mul_assoc]
  have ht : Matrix.trace T = 1 := by
    norm_num [T, Matrix.trace, Classification.partialTranspose, nativeMatter,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hc : T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ptEigenvalues i : ℂ)) := by
    rw [show T = _ from pt_diagonalized, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      show basisᴴ * basis = 1 from basis_valid, Matrix.one_mul, Matrix.charpoly_diagonal]
  rw [negativity_of_charpoly T hT ht ptEigenvalues hc]
  norm_num [ptEigenvalues, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The original native entanglement coordinate on the exact common point. -/
theorem same_experiment_entanglement_signal (m : Model) (hc : m.core = core)
    (hp : HEq m.point point) : entanglementSignal m = 4801/10000 := by
  cases m with
  | mk C p =>
    change C = core at hc
    subst C
    change HEq p point at hp
    have h : p = point := eq_of_heq hp
    subst p
    exact actual_native_negativity

theorem same_experiment_gie_positive (m : Model) (hc : m.core = core)
    (hp : HEq m.point point) :
    thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000) := by
  rw [same_experiment_entanglement_signal m hc hp]
  norm_num [thresholdCompatible]

/-- The native and temporal positive coordinates on one unchanged represented
experiment, with the original same-system temporal attachment. -/
theorem same_experiment_positive_signals (m : Model) (hc : m.core = core)
    (hp : HEq m.point point) (ht : m.temporal = QuantumSixStateCore.temporal)
    (hw : HEq m.temporalWord QuantumSixStateCore.temporalWord) :
    thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000) ∧
      ZychPrimitiveLaw m.temporal ∧ TemporalAttachmentLaw m ∧ temporalCompatible .pos m :=
  ⟨same_experiment_gie_positive m hc hp,
    QuantumSixStateTemporalSignal.same_experiment_temporal m hc hp ht hw⟩

#print axioms bm_controlled
#print axioms bm_preserves_marginal
#print axioms native_terminal_factor
#print axioms actual_native_matrix
#print axioms actual_negative_eigenpair
#print axioms actual_native_negativity
#print axioms same_experiment_entanglement_signal
#print axioms same_experiment_gie_positive
#print axioms same_experiment_positive_signals

end SixBirdsQGGR.Verdict.QuantumSixStateNativeSignal
end
