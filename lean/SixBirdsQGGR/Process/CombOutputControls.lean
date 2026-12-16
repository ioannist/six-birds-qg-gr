import SixBirdsQGGR.Process.CombProgramOutput
import SixBirdsQGGR.Process.CombMixtureOutput

/-! A complete circuit transfers both local ancillary inputs to final F.
An entangled final context is retained; its AB marginal alone is insufficient.
All numerical readouts below are exact closed instances of actual native output. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb.OutputControls

def circuit : Circuit Unit Unit Qubit Unit Unit where
  source := fun _ p => if p.1=0 then 1 else 0
  source_normalized := by simp [Fin.sum_univ_two]
  link := fun _ p q => if p.1=0 ∧ p.2=q.1 then 1 else 0
  link_complete := by
    ext ⟨a,ea⟩ ⟨b,eb⟩
    cases ea; cases eb
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]
  last := fun _ => 1
  last_complete := by simp

def swapBox (h : Qubit) : CMatrix Qubit (Qubit×Qubit) :=
  fun o p => if p.2=h ∧ o=p.1 then 1 else 0

theorem swap_box_complete : ∑ h, (swapBox h).conjTranspose * swapBox h = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    norm_num [swapBox,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]

theorem transfer_amplitude (h k : Qubit) (f : Final) (ab : Qubit×Qubit) :
    finalAmplitude circuit (swapBox h) (swapBox k) () () () f ab =
      if h=0 ∧ k=0 ∧ f=(ab.2,ab.1) then 1 else 0 := by
  rcases f with ⟨t,c⟩
  rcases ab with ⟨a,b⟩
  fin_cases h <;> fin_cases k <;> fin_cases t <;> fin_cases c <;>
    fin_cases a <;> fin_cases b <;>
      norm_num [finalAmplitude,afterB,afterLink,afterA,circuit,swapBox,
        Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]

variable {γ : Type*} [Fintype γ] [DecidableEq γ]
def transfer (f : γ×Final) : (Qubit×Qubit)×γ := ((f.2.2,f.2.1),f.1)
def transferOperator : CMatrix (γ×Final) ((Qubit×Qubit)×γ) :=
  (1 : CMatrix ((Qubit×Qubit)×γ) ((Qubit×Qubit)×γ)).submatrix transfer id

theorem transfer_operator (h k : Qubit) (r u v : Unit) :
    nativeOperator (γ:=γ) circuit (swapBox h) (swapBox k) r u v =
      if h=0 ∧ k=0 then transferOperator else 0 := by
  cases r; cases u; cases v
  ext f q
  by_cases hh : h=0 <;> by_cases hk : k=0 <;>
    simp [nativeOperator,transfer_amplitude,transferOperator,transfer,
      Matrix.submatrix_apply,Matrix.one_apply,hh,hk,Prod.ext_iff,
      and_assoc,and_left_comm,and_comm,eq_comm,ite_and]

/-- Full matrix transfer, for every complex shared ancillary input, with all
hidden reports summed incoherently and final context kept. -/
theorem transfer_output (σ : CMatrix ((Qubit×Qubit)×γ) ((Qubit×Qubit)×γ)) :
    nativeOutput circuit swapBox swapBox σ = σ.submatrix transfer transfer := by
  unfold nativeOutput
  simp only [Finset.univ_unique,Finset.sum_singleton]
  simp_rw [transfer_operator]
  simp only [Fin.sum_univ_two,
    if_true,if_false,zero_ne_one,one_ne_zero,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.conjTranspose_zero,add_zero,zero_add]
  ext f g
  simp [transferOperator,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.submatrix_apply,Matrix.one_apply,ite_mul,mul_ite,apply_ite]

def sharedVector (p : (Qubit×Qubit)×Qubit) : ℂ :=
  if p=((0,0),0) then 3/5 else if p=((1,1),1) then (4/5 : ℂ)*Complex.I else 0
def shared : CMatrix ((Qubit×Qubit)×Qubit) ((Qubit×Qubit)×Qubit) :=
  Matrix.vecMulVec sharedVector (star sharedVector)
def forgotten : CMatrix ((Qubit×Qubit)×Qubit) ((Qubit×Qubit)×Qubit) :=
  Matrix.diagonal (fun p => shared p p)


theorem shared_positive : shared.PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star sharedVector

theorem shared_trace : Matrix.trace shared = 1 := by
  norm_num [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    shared,sharedVector,Matrix.vecMulVec,Complex.ext_iff,Complex.mul_re,
    Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]

theorem forgotten_positive : forgotten.PosSemidef :=
  Matrix.PosSemidef.diagonal (fun _ => shared_positive.diag_nonneg)

theorem forgotten_trace : Matrix.trace forgotten = 1 := by
  simpa only [forgotten,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq] using shared_trace

theorem same_AB_marginal : partialTraceRight shared = partialTraceRight forgotten := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [partialTraceRight,shared,forgotten,sharedVector,Matrix.vecMulVec,
      Matrix.diagonal_apply,Fin.sum_univ_two]

theorem shared_output_entry :
    nativeOutput circuit swapBox swapBox shared (0,0,0) (1,1,1) = -(12/25 : ℂ)*Complex.I := by
  rw [transfer_output]
  norm_num [transfer,shared,sharedVector,Matrix.vecMulVec,Complex.ext_iff,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]

theorem forgotten_output_entry :
    nativeOutput circuit swapBox swapBox forgotten (0,0,0) (1,1,1) = 0 := by
  rw [transfer_output]
  norm_num [transfer,forgotten,Matrix.diagonal_apply]

theorem shared_output_ne : nativeOutput circuit swapBox swapBox shared ≠
    nativeOutput circuit swapBox swapBox forgotten := by
  intro h
  have he := congrArg (fun M : CMatrix (Qubit×Final) (Qubit×Final) => M (0,0,0) (1,1,1)) h
  dsimp only at he
  rw [shared_output_entry,forgotten_output_entry] at he
  norm_num [Complex.ext_iff] at he

end SixBirdsQGGR.Process.Comb.OutputControls
