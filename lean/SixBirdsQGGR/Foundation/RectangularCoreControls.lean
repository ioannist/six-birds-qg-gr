import SixBirdsQGGR.Foundation.Spectral

/-! Exact mechanism controls: normalized Bell state and a genuinely positive
but non-CP map, ancillary coherence loss, wrong coordinate swap, heterogeneous
input/output, and the empty-ancilla boundary. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.RectangularAmplification.Controls
abbrev Q := Fin 2
abbrev QQ := Q × Q

def bellVector (p : QQ) : ℂ := if p.1=p.2 then 1 else 0

def bell : CMatrix QQ QQ := (1/2 : ℝ) • Matrix.vecMulVec bellVector (star bellVector)

theorem bell_positive : bell.PosSemidef := by
  exact (Matrix.posSemidef_vecMulVec_self_star bellVector).smul (by norm_num : (0:ℝ)≤1/2)

theorem bell_trace : Matrix.trace bell=1 := by
  norm_num [bell,bellVector,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two,
    Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]

def singlet (p : QQ) : ℂ := if p=(0,1) then 1 else if p=(1,0) then -1 else 0

/-- Ordinary transpose is positive on every finite system. -/
theorem transpose_positive {ι : Type*} (M : CMatrix ι ι) (hM : M.PosSemidef) :
    M.transpose.PosSemidef := hM.transpose

/-- The amplified transpose has a strictly negative actual quadratic form on
an actual positive trace-one Bell state. -/
theorem transpose_bell_negative :
    star singlet ⬝ᵥ (block Matrix.transpose bell *ᵥ singlet)=(-1 : ℂ) := by
  norm_num [block,bell,bellVector,singlet,dotProduct,Matrix.mulVec,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.vecMulVec_apply,
    Matrix.smul_apply,smul_eq_mul]

theorem transpose_not_completely_positive :
    ¬ (block Matrix.transpose bell).PosSemidef := by
  intro h
  have hn := h.dotProduct_mulVec_nonneg singlet
  rw [transpose_bell_negative] at hn
  norm_num at hn

/-- The failure is an explicit instance of the universal CP predicate. -/
theorem positive_does_not_imply_cp :
    (∀ M : CMatrix Q Q,M.PosSemidef→M.transpose.PosSemidef) ∧
    ¬ (∀ M : CMatrix QQ QQ,M.PosSemidef→(block Matrix.transpose M).PosSemidef) := by
  refine ⟨fun M hM => transpose_positive M hM,?_⟩
  intro h
  exact transpose_not_completely_positive (h bell bell_positive)

/-- Deleting off-diagonal ancilla blocks differs even for the identity map. -/
def loseAncillaCoherence (M : CMatrix QQ QQ) : CMatrix QQ QQ :=
  fun i j => if i.2=j.2 then M i j else 0

theorem missing_ancilla_offdiagonal_rejected :
    block (id : CMatrix Q Q→CMatrix Q Q) bell ≠ loseAncillaCoherence bell := by
  intro h
  have he := congrArg (fun M : CMatrix QQ QQ => M (0,0) (1,1)) h
  norm_num [block,loseAncillaCoherence,bell,bellVector,
    Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul] at he

/-- A wrong swap within a rectangular product matrix changes the operation.
The diagonal projector probes the first system coordinate. -/
def wrongSwap (M : CMatrix QQ QQ) : CMatrix QQ QQ :=
  fun i j => M (i.2,i.1) (j.2,j.1)

def marked : CMatrix QQ QQ := Matrix.single (0,1) (0,1) 1

theorem tensor_index_swap_rejected :
    block (id : CMatrix Q Q→CMatrix Q Q) marked ≠ wrongSwap marked := by
  intro h
  have he := congrArg (fun M : CMatrix QQ QQ => M (0,1) (0,1)) h
  norm_num [block,wrongSwap,marked,Matrix.single_apply] at he

/-- Isometric inclusion from a two-dimensional input into a three-dimensional
output, retaining a zero unused ambient row. -/
def inclusion : Unit → CMatrix (Fin 3) (Fin 2) := fun _ o i => if o.val=2*i.val then 1 else 0

theorem inclusion_complete : ∑ r, (inclusion r)ᴴ*inclusion r=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inclusion,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_three,
      Matrix.one_apply] <;> decide

theorem heterogeneous_instance (M : CMatrix (Fin 2 × Q) (Fin 2 × Q))
    (hM : M.PosSemidef) :
    (block (krausMap inclusion) M).PosSemidef ∧
    Matrix.trace (block (krausMap inclusion) M)=Matrix.trace M :=
  ⟨completely_positive inclusion M hM,trace_preserving inclusion inclusion_complete M⟩

theorem heterogeneous_offdiagonal (M : CMatrix (Fin 2 × Q) (Fin 2 × Q)) :
    block (krausMap inclusion) M (2,0) (0,1)=M (1,0) (0,1) := by
  norm_num [block,krausMap,inclusion,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_two]

theorem empty_ancilla_instance (M : CMatrix (Fin 2 × Fin 0) (Fin 2 × Fin 0))
    (hM : M.PosSemidef) :
    (block (krausMap inclusion) M).PosSemidef ∧
    Matrix.trace (block (krausMap inclusion) M)=Matrix.trace M ∧
    block (krausMap inclusion) M=0 :=
  ⟨completely_positive inclusion M hM,trace_preserving inclusion inclusion_complete M,
    empty_ancilla _ M⟩

theorem zero_hermitian_dimension : Module.finrank ℝ (HS.HermitianSpace (Fin 0))=0 := by
  simpa using HS.finrank_hermitianSpace (Fin 0)

/-- Completeness is necessary for a general trace claim: the zero CP map loses trace. -/
theorem completeness_drop_rejected :
    Matrix.trace (block (krausMap (fun _ : Unit => (0 : CMatrix (Fin 1) (Fin 1))))
      (1 : CMatrix (Fin 1 × Fin 1) (Fin 1 × Fin 1))) ≠
      Matrix.trace (1 : CMatrix (Fin 1 × Fin 1) (Fin 1 × Fin 1)) := by
  simp [block,krausMap,Matrix.trace,Fintype.sum_prod_type]

end SixBirdsQGGR.RectangularAmplification.Controls
