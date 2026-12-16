import SixBirdsQGGR.Mediation.WeylHalfPhase
import SixBirdsQGGR.Mediation.PhaseToCnot
import SixBirdsQGGR.Mediation.ProcessEmbedding

/-! P2737 UNEXECUTED SOURCE. Nine explicit native local opcodes on SAME
original Fin d, d>=2, synthesize CNOT_AB tensor identity_M. The two Weyl
phase blocks and all local rotations are constructed matrices. No direct AB
opcode, extra M, blank state, supplied phase sign/conjugator/circuit equality
or residual global phase occurs. Complementary analytic Sources are not yet
claimed genuine imports; physical admission and full D2 remain separate. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.WeylNativeCnot
open FixedMediatorWords ProcessEmbedding WeylMediatorPhase WeylHalfPhase
open PhaseToCnot (V R P E CNOT)

inductive Code where
  | ax | bz | axd | bzd | brd | bvd | bv | ap | br
  deriving DecidableEq

def lab : Code → Lab
  | .ax | .axd | .ap => .a
  | .bz | .bzd | .brd | .bvd | .bv | .br => .b

def localOperation (d : ℕ) : Code → CMatrix (Qubit × Fin d) (Qubit × Fin d)
  | .ax => ControlledSchur.controlled (xControl d)
  | .bz => ControlledSchur.controlled (zControl d (omega d))
  | .axd => ControlledSchur.controlled (fun a => (xControl d a)ᴴ)
  | .bzd => ControlledSchur.controlled (fun b => (zControl d (omega d) b)ᴴ)
  | .brd => (R (halfPhase d))ᴴ ⊗ₖ (1 : CMatrix (Fin d) (Fin d))
  | .bvd => (V (halfPhase d))ᴴ ⊗ₖ (1 : CMatrix (Fin d) (Fin d))
  | .bv => V (halfPhase d) ⊗ₖ (1 : CMatrix (Fin d) (Fin d))
  | .ap => P (halfPhase d) ⊗ₖ (1 : CMatrix (Fin d) (Fin d))
  | .br => R (halfPhase d) ⊗ₖ (1 : CMatrix (Fin d) (Fin d))

theorem tensor_identity_valid (d : ℕ) (T : CMatrix Qubit Qubit) (hT : IsEncoding T) :
    IsEncoding (T ⊗ₖ (1 : CMatrix (Fin d) (Fin d))) := by
  change (T ⊗ₖ (1 : CMatrix (Fin d) (Fin d)))ᴴ * (T ⊗ₖ 1)=1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    show Tᴴ*T=1 from hT, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

theorem localOperation_valid (d : ℕ) (hd : 2 ≤ d) (c : Code) :
    IsEncoding (localOperation d c) := by
  obtain ⟨hn,hc⟩ := actual_phase_inputs d hd
  cases c
  · exact ControlledSchur.controlled_isometry _ (xControl_valid d)
  · exact ControlledSchur.controlled_isometry _ (zControl_valid d (omega d) (omega_unit d))
  · exact ControlledSchur.controlled_isometry _ (fun a => encoding_adjoint _ (xControl_valid d a))
  · exact ControlledSchur.controlled_isometry _
      (fun b => encoding_adjoint _ (zControl_valid d (omega d) (omega_unit d) b))
  · exact tensor_identity_valid d _ (encoding_adjoint _ (PhaseToCnot.R_valid _ hn hc))
  · exact tensor_identity_valid d _ (encoding_adjoint _ (PhaseToCnot.V_valid _ hc))
  · exact tensor_identity_valid d _ (PhaseToCnot.V_valid _ hc)
  · exact tensor_identity_valid d _ (PhaseToCnot.P_valid _ hn)
  · exact tensor_identity_valid d _ (PhaseToCnot.R_valid _ hn hc)

def alphabet (d : ℕ) (hd : 2 ≤ d) : NativeAlphabet Code (Fin d) :=
  ⟨lab, localOperation d, localOperation_valid d hd⟩

theorem primitive_local (d : ℕ) (hd : 2 ≤ d) (c : Code) :
    globalOperation (alphabet d hd) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation d c).submatrix agLayout agLayout ∨
    globalOperation (alphabet d hd) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation d c).submatrix bgLayout bgLayout :=
  globalOperation_local (alphabet d hd) c

theorem primitive_valid (d : ℕ) (hd : 2 ≤ d) (c : Code) :
    IsEncoding (globalOperation (alphabet d hd) c) := globalOperation_valid (alphabet d hd) c

def commBlock : List Code := [.ax,.bz,.axd,.bzd]
def commSchedule : ℕ → List Code := fun n => (List.replicate n commBlock).flatten
def schedule (d : ℕ) : List Code :=
  [.brd,.bvd] ++ commSchedule (d/2) ++ [.bv] ++ commSchedule (d/2) ++ [.ap,.br]

theorem commSchedule_length (n : ℕ) : (commSchedule n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (commBlock++commSchedule n).length=4*(n+1)
    rw [List.length_append, ih]
    change 4+4*n=4*(n+1)
    omega

theorem schedule_length (d : ℕ) : (schedule d).length=8*(d/2)+5 := by
  simp [schedule, commSchedule_length] <;> omega

theorem circuit_append (d : ℕ) (hd : 2 ≤ d) (s t : List Code) :
    circuit (alphabet d hd) (s++t)=circuit (alphabet d hd) t*circuit (alphabet d hd) s := by
  induction s with
  | nil =>
    change circuit (alphabet d hd) t=circuit (alphabet d hd) t*1
    exact (Matrix.mul_one _).symm
  | cons c s ih =>
    change circuit (alphabet d hd) (s++t)*globalOperation (alphabet d hd) c =
      circuit (alphabet d hd) t*(circuit (alphabet d hd) s*globalOperation (alphabet d hd) c)
    rw [ih, Matrix.mul_assoc]

theorem circuit_single (d : ℕ) (hd : 2 ≤ d) (c : Code) :
    circuit (alphabet d hd) [c]=globalOperation (alphabet d hd) c := by
  change (1 : CMatrix (Whole (Fin d)) (Whole (Fin d)))*globalOperation (alphabet d hd) c=_
  exact Matrix.one_mul _

theorem circuit_pair (d : ℕ) (hd : 2 ≤ d) (c e : Code) :
    circuit (alphabet d hd) [c,e]=globalOperation (alphabet d hd) e*globalOperation (alphabet d hd) c := by
  change ((1 : CMatrix (Whole (Fin d)) (Whole (Fin d)))*globalOperation (alphabet d hd) e)*
    globalOperation (alphabet d hd) c=_
  rw [Matrix.one_mul]

theorem ax_dictionary (d : ℕ) (hd : 2 ≤ d) :
    globalOperation (alphabet d hd) .ax=gate (.ag (xControl d)) := rfl
theorem bz_dictionary (d : ℕ) (hd : 2 ≤ d) :
    globalOperation (alphabet d hd) .bz=gate (.bg (zControl d (omega d))) := rfl
theorem axd_dictionary (d : ℕ) (hd : 2 ≤ d) :
    globalOperation (alphabet d hd) .axd=gate (.ag (fun a => (xControl d a)ᴴ)) := rfl
theorem bzd_dictionary (d : ℕ) (hd : 2 ≤ d) :
    globalOperation (alphabet d hd) .bzd=gate (.bg (fun b => (zControl d (omega d) b)ᴴ)) := rfl

theorem commBlock_dictionary (d : ℕ) (hd : 2 ≤ d) :
    circuit (alphabet d hd) commBlock=wordMatrix (word d (omega d)) := by
  change (((1*globalOperation (alphabet d hd) .bzd)*globalOperation (alphabet d hd) .axd)*
    globalOperation (alphabet d hd) .bz)*globalOperation (alphabet d hd) .ax =
      (((1*gate (.bg (fun b => (zControl d (omega d) b)ᴴ)))*gate (.ag (fun a => (xControl d a)ᴴ)))*
        gate (.bg (zControl d (omega d))))*gate (.ag (xControl d))
  rw [ax_dictionary, bz_dictionary, axd_dictionary, bzd_dictionary]

theorem wordMatrix_append (d : ℕ) (w v : List (Letter (Fin d))) :
    wordMatrix (w++v)=wordMatrix v*wordMatrix w := by
  induction w with
  | nil =>
    change wordMatrix v=wordMatrix v*1
    exact (Matrix.mul_one _).symm
  | cons l w ih =>
    change wordMatrix (w++v)*gate l=wordMatrix v*(wordMatrix w*gate l)
    rw [ih, Matrix.mul_assoc]

theorem commSchedule_word (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    circuit (alphabet d hd) (commSchedule n)=wordMatrix (actualWord d n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change circuit (alphabet d hd) (commBlock++commSchedule n)=
      wordMatrix (word d (omega d)++actualWord d n)
    rw [circuit_append, ih, commBlock_dictionary, wordMatrix_append]

/-- Scalar phase table becomes the actual AB phase tensor the OLD M identity.
Only the four path indices are split; Fin d entries remain arbitrary. -/
theorem phase_table_tensor (d : ℕ) (z : ℂ) :
    ControlledSchur.controlled (phaseTable d z)=E z ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,e⟩,n⟩
  rw [Matrix.kroneckerMap_apply, PhaseToCnot.E_entry]
  change (if (a,b)=(c,e) then z^(a.val*b.val)*(1 : CMatrix (Fin d) (Fin d)) m n else 0)=
    (if (a,b)=(c,e) then (if (a,b)=(1,1) then z else 1) else 0)*
      (1 : CMatrix (Fin d) (Fin d)) m n
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> norm_num

theorem commSchedule_phase (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    circuit (alphabet d hd) (commSchedule n)=E (omega d^n) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) := by
  have hp : 0<d := by omega
  rw [commSchedule_word, actual_operator d hp n]
  exact phase_table_tensor d (omega d^n)

theorem halfPhase_dictionary (d : ℕ) (hd : 2 ≤ d) :
    circuit (alphabet d hd) (commSchedule (d/2))=E (halfPhase d) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) :=
  commSchedule_phase d hd (d/2)

theorem ag_tensor_dictionary (d : ℕ) (T : CMatrix Qubit Qubit) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ (T ⊗ₖ (1 : CMatrix (Fin d) (Fin d)))).submatrix agLayout agLayout =
      (T ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) := by
  delta FixedMediatorWords.agLayout
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,e⟩,n⟩
  change (1 : CMatrix Qubit Qubit) b e*(T a c*(1 : CMatrix (Fin d) (Fin d)) m n)=
    (T a c*(1 : CMatrix Qubit Qubit) b e)*(1 : CMatrix (Fin d) (Fin d)) m n
  ring

theorem bg_tensor_dictionary (d : ℕ) (T : CMatrix Qubit Qubit) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ (T ⊗ₖ (1 : CMatrix (Fin d) (Fin d)))).submatrix bgLayout bgLayout =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ T) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) := by
  delta FixedMediatorWords.bgLayout
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,e⟩,n⟩
  change (1 : CMatrix Qubit Qubit) a c*(T b e*(1 : CMatrix (Fin d) (Fin d)) m n)=
    ((1 : CMatrix Qubit Qubit) a c*T b e)*(1 : CMatrix (Fin d) (Fin d)) m n
  ring

theorem brd_dictionary (d : ℕ) (hd : 2 ≤ d) : globalOperation (alphabet d hd) .brd=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ (R (halfPhase d))ᴴ) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) :=
  bg_tensor_dictionary d _
theorem bvd_dictionary (d : ℕ) (hd : 2 ≤ d) : globalOperation (alphabet d hd) .bvd=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ (V (halfPhase d))ᴴ) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) :=
  bg_tensor_dictionary d _
theorem bv_dictionary (d : ℕ) (hd : 2 ≤ d) : globalOperation (alphabet d hd) .bv=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ V (halfPhase d)) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) :=
  bg_tensor_dictionary d _
theorem ap_dictionary (d : ℕ) (hd : 2 ≤ d) : globalOperation (alphabet d hd) .ap=
    (P (halfPhase d) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) :=
  ag_tensor_dictionary d _
theorem br_dictionary (d : ℕ) (hd : 2 ≤ d) : globalOperation (alphabet d hd) .br=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ R (halfPhase d)) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) :=
  bg_tensor_dictionary d _

theorem schedule_product (d : ℕ) (hd : 2 ≤ d) :
    circuit (alphabet d hd) (schedule d)=globalOperation (alphabet d hd) .br*
      globalOperation (alphabet d hd) .ap*circuit (alphabet d hd) (commSchedule (d/2))*
        globalOperation (alphabet d hd) .bv*circuit (alphabet d hd) (commSchedule (d/2))*
          globalOperation (alphabet d hd) .bvd*globalOperation (alphabet d hd) .brd := by
  simp only [schedule, circuit_append, circuit_pair, circuit_single, Matrix.mul_assoc]

theorem circuit_dictionary (d : ℕ) (hd : 2 ≤ d) :
    circuit (alphabet d hd) (schedule d)=CNOT ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) := by
  obtain ⟨hn,hc⟩ := actual_phase_inputs d hd
  rw [schedule_product, br_dictionary, ap_dictionary, halfPhase_dictionary,
    bv_dictionary, bvd_dictionary, brd_dictionary]
  calc
    _ = (((1 : CMatrix Qubit Qubit) ⊗ₖ R (halfPhase d)) *
      (P (halfPhase d) ⊗ₖ (1 : CMatrix Qubit Qubit)) * E (halfPhase d) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ V (halfPhase d)) * E (halfPhase d) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (V (halfPhase d))ᴴ) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (R (halfPhase d))ᴴ)) ⊗ₖ (1 : CMatrix (Fin d) (Fin d)) := by
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by rw [PhaseToCnot.exact_phase_to_cnot (halfPhase d) hn hc]

theorem circuit_entry (d : ℕ) (hd : 2 ≤ d) (x y : Path) (m n : Fin d) :
    circuit (alphabet d hd) (schedule d) (x,m) (y,n)=
      (if x=(y.1, if y.1=0 then y.2 else PhaseToCnot.flip y.2) then 1 else 0)*
        (1 : CMatrix (Fin d) (Fin d)) m n := by
  rw [circuit_dictionary d hd]
  change CNOT x y*(1 : CMatrix (Fin d) (Fin d)) m n=_
  rw [PhaseToCnot.CNOT_entry]

theorem all_joint_matrix_return (d : ℕ) (hd : 2 ≤ d)
    (T : CMatrix (Whole (Fin d)) (Whole (Fin d))) :
    circuit (alphabet d hd) (schedule d)*T*(circuit (alphabet d hd) (schedule d))ᴴ=
      (CNOT ⊗ₖ (1 : CMatrix (Fin d) (Fin d)))*T*(CNOT ⊗ₖ (1 : CMatrix (Fin d) (Fin d)))ᴴ := by
  rw [circuit_dictionary d hd]

theorem all_complex_tensor_return (d : ℕ) (hd : 2 ≤ d)
    (A : CMatrix Path Path) (B : CMatrix (Fin d) (Fin d)) :
    circuit (alphabet d hd) (schedule d)*(A ⊗ₖ B)*(circuit (alphabet d hd) (schedule d))ᴴ=
      (CNOT*A*CNOTᴴ) ⊗ₖ B := by
  rw [circuit_dictionary d hd, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem native_joint_return (d : ℕ) (hd : 2 ≤ d) (τ : Density (Whole (Fin d))) :
    (nativeState (alphabet d hd) (schedule d) τ).matrix=
      (CNOT ⊗ₖ (1 : CMatrix (Fin d) (Fin d)))*τ.matrix*
        (CNOT ⊗ₖ (1 : CMatrix (Fin d) (Fin d)))ᴴ :=
  all_joint_matrix_return d hd τ.matrix

theorem native_product_return (d : ℕ) (hd : 2 ≤ d) (ρ : Density Path) (σ : Density (Fin d)) :
    (nativeState (alphabet d hd) (schedule d) (ρ.tensor σ)).matrix=
      ((ρ.encode CNOT PhaseToCnot.CNOT_valid).tensor σ).matrix :=
  all_complex_tensor_return d hd ρ.matrix σ.matrix

theorem partialTrace_tensor (d : ℕ) (A : CMatrix Path Path) (σ : Density (Fin d)) :
    partialTraceRight (A ⊗ₖ σ.matrix)=A := by
  ext x y
  change (∑ m : Fin d, A x y*σ.matrix m m)=A x y
  rw [← Finset.mul_sum]
  change A x y*Matrix.trace σ.matrix=A x y
  rw [σ.trace_one, mul_one]

theorem native_reduced_return (d : ℕ) (hd : 2 ≤ d) (ρ : Density Path) (σ : Density (Fin d)) :
    ((nativeState (alphabet d hd) (schedule d) (ρ.tensor σ)).marginalRight).matrix=
      (ρ.encode CNOT PhaseToCnot.CNOT_valid).matrix := by
  change partialTraceRight (nativeState (alphabet d hd) (schedule d) (ρ.tensor σ)).matrix=_
  rw [native_product_return]
  exact partialTrace_tensor d _ σ

end SixBirdsQGGR.Mediation.WeylNativeCnot

#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.localOperation_valid
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.primitive_local
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.primitive_valid
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.commSchedule_length
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.schedule_length
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.commBlock_dictionary
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.commSchedule_word
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.phase_table_tensor
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.commSchedule_phase
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.halfPhase_dictionary
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.ag_tensor_dictionary
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.bg_tensor_dictionary
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.schedule_product
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.circuit_entry
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.all_joint_matrix_return
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.all_complex_tensor_return
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.native_joint_return
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.native_product_return
#print axioms SixBirdsQGGR.Mediation.WeylNativeCnot.native_reduced_return
end
